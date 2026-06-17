"""Sample new formulas from a trained MapSeek-Symbolic Transformer."""

from __future__ import annotations

import argparse
import time
from pathlib import Path

import torch
from torch.nn import functional as F

from mapseek.common.formats import read_formula_file, write_formula_file
from .model import (
    CharDataset,
    ModelConfig,
    Transformer,
    load_training_metadata,
    resolve_device,
)


def build_dataset_from_metadata(metadata: dict[str, object]) -> CharDataset:
    """Reconstruct the character vocabulary from saved training metadata."""

    chars = metadata["dataset"]["chars"]
    max_word_length = metadata["dataset"]["max_word_length"]
    return CharDataset(words=[], chars=chars, max_word_length=max_word_length)


def load_trained_model(
    work_dir: str | Path,
    device: str,
) -> tuple[Transformer, CharDataset, dict[str, object]]:
    """Load a trained model together with the vocabulary metadata it expects."""

    work_dir = Path(work_dir)
    metadata = load_training_metadata(work_dir)
    dataset = build_dataset_from_metadata(metadata)
    model_config = ModelConfig(**metadata["model"])
    model = Transformer(model_config)
    state_dict = torch.load(
        work_dir / "model.pt",
        map_location=device,
        weights_only=True,
    )
    model.load_state_dict(state_dict)
    model.to(device)
    return model, dataset, metadata


@torch.no_grad()
def generate(
    model: Transformer,
    idx: torch.Tensor,
    max_new_tokens: int,
    temperature: float = 1.2,
    top_k: int | None = None,
) -> torch.Tensor:
    """Autoregressively sample token ids from the trained Transformer."""

    block_size = model.get_block_size()
    for _ in range(max_new_tokens):
        idx_cond = idx if idx.size(1) <= block_size else idx[:, -block_size:]
        logits, _ = model(idx_cond)
        logits = logits[:, -1, :] / temperature
        if top_k is not None:
            top_k = min(top_k, logits.size(-1))
            values, _ = torch.topk(logits, top_k)
            logits[logits < values[:, [-1]]] = -float("inf")
        probabilities = F.softmax(logits, dim=-1)
        idx_next = torch.multinomial(probabilities, num_samples=1)
        idx = torch.cat((idx, idx_next), dim=1)
    return idx


def generate_formulas(
    model: Transformer,
    dataset: CharDataset,
    num_samples: int,
    batch_size: int,
    device: str,
    temperature: float,
    top_k: int | None,
    existing_formulas: set[str],
) -> list[str]:
    """Sample unique formulas while filtering out already-seen ones."""

    model.eval()
    unique_formulas: set[str] = set()
    output: list[str] = []
    steps = dataset.get_output_length() - 1
    start_time = time.time()

    with torch.no_grad():
        while len(unique_formulas) < num_samples:
            start = torch.zeros(batch_size, 1, dtype=torch.long, device=device)
            sampled = generate(
                model,
                start,
                max_new_tokens=steps,
                temperature=temperature,
                top_k=top_k,
            ).cpu()
            for row in sampled:
                tokens = row[1:].tolist()
                stop_index = tokens.index(0) if 0 in tokens else len(tokens)
                formula = dataset.decode(tokens[:stop_index])
                if formula and formula not in existing_formulas and formula not in unique_formulas:
                    unique_formulas.add(formula)
                    output.append(formula)
                    if len(unique_formulas) >= num_samples:
                        break

    elapsed = time.time() - start_time
    print(f"Generated {len(output)} formulas in {elapsed:.1f}s")
    return output


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Sample formulas from a trained MapSeek-Symbolic Transformer.")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="Output formula file (.jsonl recommended).")
    parser.add_argument("--num-samples", type=int, default=1_000_000)
    parser.add_argument("--batch-size", type=int, default=4096)
    parser.add_argument("--temperature", type=float, default=1.2)
    parser.add_argument("--top-k", type=int, default=-1)
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--seed", type=int, default=3407)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    args.device = resolve_device(args.device)
    torch.manual_seed(args.seed)
    if args.device.startswith("cuda"):
        torch.cuda.manual_seed_all(args.seed)
    model, dataset, _ = load_trained_model(args.work_dir, args.device)

    existing_formulas: set[str] = set()
    if args.output.exists():
        existing_formulas = set(read_formula_file(args.output))

    formulas = generate_formulas(
        model=model,
        dataset=dataset,
        num_samples=args.num_samples,
        batch_size=args.batch_size,
        device=args.device,
        temperature=args.temperature,
        top_k=None if args.top_k < 0 else args.top_k,
        existing_formulas=existing_formulas,
    )

    write_formula_file(args.output, formulas, append=True)


if __name__ == "__main__":
    main()
