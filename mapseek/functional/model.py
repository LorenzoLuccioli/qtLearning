"""Transformer model and training utilities for MapSeek-Functional."""

from __future__ import annotations

import math
from dataclasses import asdict, dataclass

import torch
import torch.nn as nn
from torch.utils.data import DataLoader, Dataset, TensorDataset


@dataclass(slots=True)
class FunctionalModelConfig:

    n: int = 14
    d_model: int = 128
    num_layers: int = 8
    num_heads: int = 4
    feedforward_dim: int = 256
    dropout: float = 0.0


class PartitionSelfAttention(nn.Module):
    """Multi-head self-attention that exposes pre-softmax attention logits."""

    def __init__(self, config: FunctionalModelConfig) -> None:
        super().__init__()
        if config.d_model % config.num_heads != 0:
            raise ValueError("d_model must be divisible by num_heads")
        self.d_model = config.d_model
        self.num_heads = config.num_heads
        self.head_dim = config.d_model // config.num_heads
        self.q_proj = nn.Linear(config.d_model, config.d_model)
        self.k_proj = nn.Linear(config.d_model, config.d_model)
        self.v_proj = nn.Linear(config.d_model, config.d_model)
        self.out_proj = nn.Linear(config.d_model, config.d_model)
        self.dropout = nn.Dropout(config.dropout)

    def forward(
        self,
        x: torch.Tensor,
        mask: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        batch_size, n, _ = x.shape
        q = self.q_proj(x).view(batch_size, n, self.num_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(x).view(batch_size, n, self.num_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(x).view(batch_size, n, self.num_heads, self.head_dim).transpose(1, 2)

        scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(self.head_dim)
        if mask is not None:
            scores = scores.masked_fill(~mask.unsqueeze(1), float("-inf"))

        weights = torch.softmax(scores, dim=-1)
        attended = torch.matmul(self.dropout(weights), v)
        attended = attended.transpose(1, 2).contiguous().view(batch_size, n, self.d_model)
        return self.out_proj(attended), scores


class TransformerLayer(nn.Module):
    """Encoder layer with optional partition masking."""

    def __init__(self, config: FunctionalModelConfig, *, use_mask: bool) -> None:
        super().__init__()
        self.use_mask = use_mask
        self.self_attn = PartitionSelfAttention(config)
        self.norm1 = nn.LayerNorm(config.d_model)
        self.feedforward = nn.Sequential(
            nn.Linear(config.d_model, config.feedforward_dim),
            nn.ReLU(inplace=True),
            nn.Linear(config.feedforward_dim, config.d_model),
        )
        self.norm2 = nn.LayerNorm(config.d_model)

    def forward(self, x: torch.Tensor, partition_mask: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        attention_mask = partition_mask if self.use_mask else None
        attended, scores = self.self_attn(x, attention_mask)
        x = self.norm1(x + attended)
        x = self.norm2(x + self.feedforward(x))
        return x, scores


class FunctionalTransformer(nn.Module):
    """Transformer encoder for statistic discovery."""

    def __init__(self, config: FunctionalModelConfig) -> None:
        super().__init__()
        self.config = config
        self.n = config.n
        self.input_proj = nn.Linear(1, config.d_model, bias=True)
        layers: list[TransformerLayer] = []
        use_mask = config.num_layers % 2 == 0
        for index in range(config.num_layers):
            mask_flag = False if index == config.num_layers - 1 else use_mask
            layers.append(TransformerLayer(config, use_mask=mask_flag))
            use_mask = not use_mask
        self.layers = nn.ModuleList(layers)
        self.loss_fn = nn.BCEWithLogitsLoss()
        self.apply(self._init_weights)

    def _init_weights(self, module: nn.Module) -> None:
        if isinstance(module, nn.Linear):
            nn.init.xavier_uniform_(module.weight)
            if module.bias is not None:
                nn.init.zeros_(module.bias)

    def initial_tokens(self, batch_size: int, device: torch.device) -> torch.Tensor:
        positions = torch.linspace(0.0, 1.0, self.n, device=device).view(1, self.n, 1)
        return self.input_proj(positions.expand(batch_size, -1, -1))

    def forward(self, partition: torch.Tensor) -> torch.Tensor:
        batch_size = partition.size(0)
        x = self.initial_tokens(batch_size, partition.device)
        mask = partition > 0
        attention_scores = None
        for layer in self.layers:
            x, attention_scores = layer(x, mask)
        assert attention_scores is not None
        return attention_scores.mean(dim=1)

    def training_loss(self, partition: torch.Tensor, target: torch.Tensor) -> torch.Tensor:
        logits = self(partition)
        return self.loss_fn(logits, target)

    def config_payload(self) -> dict[str, object]:
        return asdict(self.config)


def resolve_device(device: str) -> str:
    """Resolve ``auto`` to the best available torch device."""

    if device != "auto":
        return device
    if torch.cuda.is_available():
        return "cuda"
    if hasattr(torch.backends, "mps") and torch.backends.mps.is_available():
        return "mps"
    return "cpu"


def _make_loader(
    inputs: torch.Tensor,
    targets: torch.Tensor,
    indices: list[int],
    *,
    batch_size: int,
    shuffle: bool,
    num_workers: int,
    pin_memory: bool,
) -> DataLoader[tuple[torch.Tensor, torch.Tensor]]:
    subset = TensorDataset(inputs[indices], targets[indices])
    return DataLoader(
        subset,
        batch_size=batch_size,
        shuffle=shuffle,
        num_workers=num_workers,
        pin_memory=pin_memory,
    )


def train_one_epoch(
    model: FunctionalTransformer,
    optimizer: torch.optim.Optimizer,
    inputs: torch.Tensor,
    targets: torch.Tensor,
    indices: list[int],
    *,
    batch_size: int,
    device: str,
    num_workers: int = 0,
) -> float:
    """Run one full supervised epoch and return mean training loss."""

    loader = _make_loader(
        inputs,
        targets,
        indices,
        batch_size=batch_size,
        shuffle=True,
        num_workers=num_workers,
        pin_memory=device.startswith("cuda"),
    )
    model.train()
    losses: list[float] = []
    for partitions, batch_targets in loader:
        partitions = partitions.to(device)
        batch_targets = batch_targets.to(device)
        optimizer.zero_grad(set_to_none=True)
        loss = model.training_loss(partitions, batch_targets)
        loss.backward()
        optimizer.step()
        losses.append(float(loss.item()))
    return float(sum(losses) / max(1, len(losses)))


@torch.inference_mode()
def evaluate_loss(
    model: FunctionalTransformer,
    inputs: torch.Tensor,
    targets: torch.Tensor,
    indices: list[int],
    *,
    batch_size: int,
    device: str,
    num_workers: int = 0,
) -> float | None:
    """Return the mean BCE loss on ``indices``, or ``None`` for an empty split."""

    if not indices:
        return None
    loader = _make_loader(
        inputs,
        targets,
        indices,
        batch_size=batch_size,
        shuffle=False,
        num_workers=num_workers,
        pin_memory=device.startswith("cuda"),
    )
    model.eval()
    losses: list[float] = []
    for partitions, batch_targets in loader:
        partitions = partitions.to(device)
        batch_targets = batch_targets.to(device)
        losses.append(float(model.training_loss(partitions, batch_targets).item()))
    return float(sum(losses) / len(losses))


@torch.inference_mode()
def predict_score_matrices(
    model: FunctionalTransformer,
    inputs: torch.Tensor,
    *,
    batch_size: int,
    device: str,
    num_workers: int = 0,
) -> torch.Tensor:
    """Return sigmoid score matrices for the full dataset."""

    dataset: Dataset[tuple[torch.Tensor]] = TensorDataset(inputs)
    loader: DataLoader[tuple[torch.Tensor]] = DataLoader(
        dataset,
        batch_size=batch_size,
        shuffle=False,
        num_workers=num_workers,
        pin_memory=device.startswith("cuda"),
    )
    model.eval()
    outputs: list[torch.Tensor] = []
    for (partitions,) in loader:
        logits = model(partitions.to(device))
        outputs.append(torch.sigmoid(logits).cpu())
    return torch.cat(outputs, dim=0)
