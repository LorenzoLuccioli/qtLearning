"""Character-level Transformer training for MapSeek-Symbolic."""

from __future__ import annotations

import argparse
import json
import math
import time
from dataclasses import asdict, dataclass
from pathlib import Path

import torch
import torch.nn as nn
from torch.nn import functional as F
from torch.utils.data import DataLoader, Dataset

from mapseek.common.formats import read_formula_file


@dataclass(slots=True)
class ModelConfig:
    """Architecture parameters for the character-level Transformer."""

    vocab_size: int
    block_size: int
    num_layers: int = 4
    embedding_dim: int = 256
    num_heads: int = 8
    feedforward_dim: int = 256


class NewGELU(nn.Module):
    """GELU variant used in the symbolic model."""

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return 0.5 * x * (
            1.0
            + torch.tanh(math.sqrt(2.0 / math.pi) * (x + 0.044715 * torch.pow(x, 3.0)))
        )


class CausalSelfAttention(nn.Module):
    """Multi-head causal self-attention."""

    def __init__(self, config: ModelConfig) -> None:
        super().__init__()
        if config.embedding_dim % config.num_heads != 0:
            raise ValueError("embedding_dim must be divisible by num_heads")
        self.num_heads = config.num_heads
        self.embedding_dim = config.embedding_dim
        self.attn = nn.Linear(config.embedding_dim, 3 * config.embedding_dim)
        self.proj = nn.Linear(config.embedding_dim, config.embedding_dim)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        batch_size, seq_len, channels = x.shape
        q, k, v = self.attn(x).split(self.embedding_dim, dim=2)
        head_dim = channels // self.num_heads
        q = q.view(batch_size, seq_len, self.num_heads, head_dim).transpose(1, 2)
        k = k.view(batch_size, seq_len, self.num_heads, head_dim).transpose(1, 2)
        v = v.view(batch_size, seq_len, self.num_heads, head_dim).transpose(1, 2)
        y = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        y = y.transpose(1, 2).contiguous().view(batch_size, seq_len, channels)
        return self.proj(y)


class Block(nn.Module):
    """Pre-norm Transformer block."""

    def __init__(self, config: ModelConfig) -> None:
        super().__init__()
        self.ln_1 = nn.LayerNorm(config.embedding_dim)
        self.attn = CausalSelfAttention(config)
        self.ln_2 = nn.LayerNorm(config.embedding_dim)
        self.mlp = nn.Sequential(
            nn.Linear(config.embedding_dim, config.feedforward_dim),
            NewGELU(),
            nn.Linear(config.feedforward_dim, config.embedding_dim),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        x = x + self.attn(self.ln_1(x))
        x = x + self.mlp(self.ln_2(x))
        return x


class Transformer(nn.Module):
    """Decoder-only Transformer over symbolic-formula characters."""

    def __init__(self, config: ModelConfig) -> None:
        super().__init__()
        self.block_size = config.block_size
        self.embedding = nn.Embedding(config.vocab_size, config.embedding_dim)
        self.position = nn.Embedding(config.block_size, config.embedding_dim)
        self.blocks = nn.ModuleList(Block(config) for _ in range(config.num_layers))
        self.ln_f = nn.LayerNorm(config.embedding_dim)
        self.head = nn.Linear(config.embedding_dim, config.vocab_size, bias=False)
        self.apply(self._init_weights)

    def _init_weights(self, module: nn.Module) -> None:
        if isinstance(module, nn.Linear):
            torch.nn.init.normal_(module.weight, mean=0.0, std=0.02)
            if module.bias is not None:
                torch.nn.init.zeros_(module.bias)
        elif isinstance(module, nn.Embedding):
            torch.nn.init.normal_(module.weight, mean=0.0, std=0.02)

    def get_block_size(self) -> int:
        return self.block_size

    def forward(
        self, idx: torch.Tensor, targets: torch.Tensor | None = None
    ) -> tuple[torch.Tensor, torch.Tensor | None]:
        batch_size, seq_len = idx.shape
        if seq_len > self.block_size:
            raise ValueError(f"Sequence length {seq_len} exceeds block size {self.block_size}")
        positions = torch.arange(0, seq_len, dtype=torch.long, device=idx.device).unsqueeze(0)
        x = self.embedding(idx) + self.position(positions)
        for block in self.blocks:
            x = block(x)
        logits = self.head(self.ln_f(x))
        loss = None
        if targets is not None:
            loss = F.cross_entropy(
                logits.view(-1, logits.size(-1)),
                targets.view(-1),
                ignore_index=-1,
            )
        return logits, loss


class CharDataset(Dataset):
    """Character dataset with index 0 reserved as the stop token.

    Inputs are shifted right by one position so generation starts from an all-0
    prefix and predicts the next character autoregressively.
    """

    def __init__(self, words: list[str], chars: list[str], max_word_length: int) -> None:
        self.words = words
        self.chars = chars
        self.max_word_length = max_word_length
        self.stoi = {char: index + 1 for index, char in enumerate(chars)}
        self.itos = {index: char for char, index in self.stoi.items()}

    def __len__(self) -> int:
        return len(self.words)

    def get_vocab_size(self) -> int:
        return len(self.chars) + 1

    def get_output_length(self) -> int:
        return self.max_word_length + 1

    def encode(self, word: str) -> torch.Tensor:
        return torch.tensor([self.stoi[char] for char in word], dtype=torch.long)

    def decode(self, indices: list[int]) -> str:
        return "".join(self.itos[index] for index in indices)

    def __getitem__(self, idx: int) -> tuple[torch.Tensor, torch.Tensor]:
        word = self.words[idx]
        encoded = self.encode(word)
        x = torch.zeros(self.max_word_length + 1, dtype=torch.long)
        y = torch.zeros(self.max_word_length + 1, dtype=torch.long)
        x[1 : 1 + len(encoded)] = encoded
        y[: len(encoded)] = encoded
        y[len(encoded) + 1 :] = -1
        return x, y


def load_words(input_file: str | Path) -> list[str]:
    """Load non-empty formulas from disk."""

    words = read_formula_file(input_file)
    if not words:
        raise ValueError(f"No formulas found in {input_file}")
    return words


def split_words(
    words: list[str],
    validation_examples: int = 1000,
    seed: int = 3407,
) -> tuple[list[str], list[str]]:
    """Randomly split formulas into train and validation sets."""

    if len(words) < 2:
        raise ValueError("Need at least two formulas to create train/validation splits")
    generator = torch.Generator().manual_seed(seed)
    permutation = torch.randperm(len(words), generator=generator).tolist()
    validation_examples = max(1, min(validation_examples, len(words) // 5, len(words) - 1))
    train_words = [words[index] for index in permutation[:-validation_examples]]
    valid_words = [words[index] for index in permutation[-validation_examples:]]
    return train_words, valid_words


def create_datasets(
    input_file: str | Path,
    validation_examples: int = 1000,
    seed: int = 3407,
) -> tuple[CharDataset, CharDataset, dict[str, object]]:
    """Build training/validation character datasets from an elite-formula file."""

    words = load_words(input_file)
    chars = sorted(set("".join(words)))
    max_word_length = max(len(word) for word in words)

    train_words, valid_words = split_words(
        words,
        validation_examples=validation_examples,
        seed=seed,
    )

    metadata = {
        "chars": chars,
        "max_word_length": max_word_length,
        "validation_examples": len(valid_words),
    }
    return (
        CharDataset(train_words, chars, max_word_length),
        CharDataset(valid_words, chars, max_word_length),
        metadata,
    )


class InfiniteDataLoader:
    """Random-replacement loader with a stable `next_batch` interface."""

    def __init__(self, dataset: Dataset, **kwargs: object) -> None:
        sampler = torch.utils.data.RandomSampler(dataset, replacement=True, num_samples=int(1e10))
        self.loader = DataLoader(dataset, sampler=sampler, **kwargs)
        self.iterator = iter(self.loader)

    def next_batch(self) -> tuple[torch.Tensor, torch.Tensor]:
        try:
            return next(self.iterator)
        except StopIteration:
            self.iterator = iter(self.loader)
            return next(self.iterator)

    def next(self) -> tuple[torch.Tensor, torch.Tensor]:
        return self.next_batch()


@torch.inference_mode()
def evaluate(model: Transformer, dataset: Dataset, device: str, batch_size: int) -> float:
    """Return mean validation loss on a dataset."""

    loader = DataLoader(dataset, shuffle=False, batch_size=batch_size, num_workers=0)
    model.eval()
    losses: list[float] = []
    for batch in loader:
        x, y = [tensor.to(device) for tensor in batch]
        _, loss = model(x, y)
        assert loss is not None
        losses.append(loss.item())
    model.train()
    return float(sum(losses) / len(losses))


def save_training_metadata(
    output_dir: Path,
    dataset_metadata: dict[str, object],
    model_config: ModelConfig,
    training_config: dict[str, object],
    best_validation_loss: float,
) -> None:
    payload = {
        "dataset": dataset_metadata,
        "model": asdict(model_config),
        "training": training_config,
        "best_validation_loss": best_validation_loss,
    }
    (output_dir / "training_metadata.json").write_text(
        json.dumps(payload, indent=2),
        encoding="utf-8",
    )


def load_training_metadata(work_dir: str | Path) -> dict[str, object]:
    """Load the JSON metadata emitted by a completed training run."""

    return json.loads((Path(work_dir) / "training_metadata.json").read_text(encoding="utf-8"))


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Train the MapSeek-Symbolic Transformer model.")
    parser.add_argument("--input-file", type=Path, required=True, help="Elite formula file (.jsonl recommended).")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--num-epochs", type=int, default=60)
    parser.add_argument("--validation-examples", type=int, default=1000)
    parser.add_argument("--batch-size", type=int, default=2048)
    parser.add_argument("--learning-rate", type=float, default=5e-5)
    parser.add_argument("--weight-decay", type=float, default=0.001)
    parser.add_argument("--num-layers", type=int, default=4)
    parser.add_argument("--num-heads", type=int, default=8)
    parser.add_argument("--embedding-dim", type=int, default=256)
    parser.add_argument("--feedforward-dim", type=int, default=256)
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--seed", type=int, default=3407)
    parser.add_argument("--num-workers", type=int, default=0)
    return parser.parse_args()


def resolve_device(device: str) -> str:
    """Resolve the requested training device."""

    if device != "auto":
        return device
    if torch.cuda.is_available():
        return "cuda"
    if hasattr(torch.backends, "mps") and torch.backends.mps.is_available():
        return "mps"
    return "cpu"


def train_model(
    model: Transformer,
    train_dataset: Dataset,
    valid_dataset: Dataset,
    *,
    device: str,
    batch_size: int,
    num_workers: int,
    learning_rate: float,
    weight_decay: float,
    num_epochs: int,
) -> tuple[dict[str, torch.Tensor], float]:
    """Train a model and return the best checkpoint state and validation loss."""

    optimizer = torch.optim.AdamW(
        model.parameters(),
        lr=learning_rate,
        weight_decay=weight_decay,
        betas=(0.9, 0.99),
        eps=1e-8,
    )

    loader = InfiniteDataLoader(
        train_dataset,
        batch_size=batch_size,
        pin_memory=device.startswith("cuda"),
        num_workers=num_workers,
    )

    steps_per_epoch = max(1, math.ceil(len(train_dataset) / batch_size))
    max_steps = steps_per_epoch * num_epochs
    use_amp = device.startswith("cuda")
    scaler = torch.amp.GradScaler("cuda") if use_amp else None

    best_validation_loss = float("inf")
    best_state = None
    log_every = max(1, max_steps // 20)

    for step in range(max_steps):
        start_time = time.time()
        x, y = [tensor.to(device) for tensor in loader.next_batch()]

        if use_amp:
            assert scaler is not None
            with torch.amp.autocast("cuda"):
                _, loss = model(x, y)
            assert loss is not None
            optimizer.zero_grad(set_to_none=True)
            scaler.scale(loss).backward()
            scaler.step(optimizer)
            scaler.update()
        else:
            _, loss = model(x, y)
            assert loss is not None
            optimizer.zero_grad(set_to_none=True)
            loss.backward()
            optimizer.step()

        if step % log_every == 0 or step == max_steps - 1:
            validation_loss = evaluate(model, valid_dataset, device, batch_size)
            if validation_loss < best_validation_loss:
                best_validation_loss = validation_loss
                best_state = {key: value.detach().cpu() for key, value in model.state_dict().items()}
            elapsed_ms = (time.time() - start_time) * 1000.0
            print(
                f"step {step + 1:>6}/{max_steps} "
                f"train_loss={loss.item():.4f} "
                f"valid_loss={validation_loss:.4f} "
                f"time_ms={elapsed_ms:.1f}"
            )

    if best_state is None:
        best_state = {key: value.detach().cpu() for key, value in model.state_dict().items()}

    return best_state, best_validation_loss


def main() -> None:
    args = parse_args()
    args.device = resolve_device(args.device)
    torch.manual_seed(args.seed)
    if args.device.startswith("cuda"):
        torch.cuda.manual_seed_all(args.seed)
        torch.backends.cuda.matmul.allow_tf32 = True
        torch.backends.cudnn.allow_tf32 = True
        torch.set_float32_matmul_precision("high")

    args.work_dir.mkdir(parents=True, exist_ok=True)

    train_dataset, valid_dataset, dataset_metadata = create_datasets(
        args.input_file,
        validation_examples=args.validation_examples,
        seed=args.seed,
    )
    model_config = ModelConfig(
        vocab_size=train_dataset.get_vocab_size(),
        block_size=train_dataset.get_output_length(),
        num_layers=args.num_layers,
        embedding_dim=args.embedding_dim,
        num_heads=args.num_heads,
        feedforward_dim=args.feedforward_dim,
    )
    model = Transformer(model_config).to(args.device)
    best_state, best_validation_loss = train_model(
        model,
        train_dataset,
        valid_dataset,
        device=args.device,
        batch_size=args.batch_size,
        num_workers=args.num_workers,
        learning_rate=args.learning_rate,
        weight_decay=args.weight_decay,
        num_epochs=args.num_epochs,
    )

    torch.save(best_state, args.work_dir / "model.pt")
    save_training_metadata(
        args.work_dir,
        dataset_metadata,
        model_config,
        {
            "batch_size": args.batch_size,
            "learning_rate": args.learning_rate,
            "weight_decay": args.weight_decay,
            "num_epochs": args.num_epochs,
            "seed": args.seed,
        },
        best_validation_loss,
    )
    print(f"Saved best checkpoint to {args.work_dir / 'model.pt'}")


if __name__ == "__main__":
    main()
