"""Iterative projection-and-update loop for MapSeek-Functional."""

from __future__ import annotations

import argparse
import json
import random
from dataclasses import asdict, dataclass
from pathlib import Path

import torch

from mapseek.common.paths import default_dataset_path, ensure_dir

from .data import FunctionalDataset, load_functional_dataset
from .model import (
    FunctionalModelConfig,
    FunctionalTransformer,
    evaluate_loss,
    predict_score_matrices,
    resolve_device,
    train_one_epoch,
)


@dataclass(slots=True)
class FunctionalSearchConfig:
    """Configuration for the public functional search loop."""

    work_dir: str
    dataset: str
    device: str = "auto"
    seed: int = 3407
    split_seed: int = 42
    validation_ratio: float = 0.01
    max_iterations: int = 1000
    warm_start_epochs: int = 0
    homogeneity: int | None = None
    batch_size: int = 32
    learning_rate: float = 1e-4
    weight_decay: float = 0.0
    num_workers: int = 0
    stop_on_zero: bool = True
    d_model: int = 128
    num_layers: int = 8
    num_heads: int = 4
    feedforward_dim: int = 256


def set_seed(seed: int, device: str) -> None:
    random.seed(seed)
    torch.manual_seed(seed)
    if device.startswith("cuda"):
        torch.cuda.manual_seed_all(seed)
        torch.backends.cuda.matmul.allow_tf32 = True
        torch.backends.cudnn.allow_tf32 = True
        torch.set_float32_matmul_precision("high")


def write_json(path: Path, payload: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def make_history_payload(
    config: FunctionalSearchConfig,
    best_iteration: int,
    best_strict_all: int | float,
    history: list[dict[str, object]],
) -> dict[str, object]:
    """Return the public JSON payload written after a functional run."""

    return {
        "config": asdict(config),
        "best_iteration": best_iteration,
        "best_strict_incorrect_all": best_strict_all,
        "history": history,
    }


def _save_best_artifacts(
    work_dir: Path,
    dataset: FunctionalDataset,
    assigned_values: list[int],
    model: FunctionalTransformer,
    iteration: int,
    strict_incorrect_all: int,
    strict_incorrect_validation: int,
) -> None:
    dataset.write_assignments(
        work_dir / "best_assignments.json",
        assigned_values,
        metadata={
            "iteration": iteration,
            "strict_incorrect_all": strict_incorrect_all,
            "strict_incorrect_validation": strict_incorrect_validation,
        },
    )
    torch.save(model.state_dict(), work_dir / "best_model.pt")


def run_search(config: FunctionalSearchConfig) -> tuple[Path, list[dict[str, object]]]:
    """Run the public MapSeek-Functional pipeline."""

    device = resolve_device(config.device)
    set_seed(config.seed, device)
    work_dir = ensure_dir(config.work_dir)

    dataset = load_functional_dataset(
        config.dataset,
        validation_ratio=config.validation_ratio,
        split_seed=config.split_seed,
        homogeneity=config.homogeneity,
    )
    model_config = FunctionalModelConfig(
        n=dataset.n,
        d_model=config.d_model,
        num_layers=config.num_layers,
        num_heads=config.num_heads,
        feedforward_dim=config.feedforward_dim,
    )
    model = FunctionalTransformer(model_config).to(device)
    optimizer = torch.optim.Adam(
        model.parameters(),
        lr=config.learning_rate,
        weight_decay=config.weight_decay,
    )

    history: list[dict[str, object]] = []
    write_json(work_dir / "config.json", asdict(config))
    write_json(
        work_dir / "model_config.json",
        model.config_payload(),
    )

    best_strict_all = float("inf")
    best_iteration = -1

    for epoch in range(1, config.warm_start_epochs + 1):
        train_loss = train_one_epoch(
            model,
            optimizer,
            dataset.inputs,
            dataset.candidate_targets,
            dataset.training_indices,
            batch_size=config.batch_size,
            device=device,
            num_workers=config.num_workers,
        )
        validation_loss = evaluate_loss(
            model,
            dataset.inputs,
            dataset.candidate_targets,
            dataset.validation_indices,
            batch_size=config.batch_size,
            device=device,
            num_workers=config.num_workers,
        )
        history.append(
            {
                "phase": "warm_start",
                "epoch": epoch,
                "train_loss": train_loss,
                "validation_loss": validation_loss,
            }
        )

    initial_outputs = predict_score_matrices(
        model,
        dataset.inputs,
        batch_size=config.batch_size,
        device=device,
        num_workers=config.num_workers,
    )
    projection = dataset.project(initial_outputs)
    history.append(
        {
            "phase": "projection",
            "iteration": 0,
            "strict_incorrect_all": projection.strict_incorrect_all,
            "strict_incorrect_validation": projection.strict_incorrect_validation,
        }
    )
    _save_best_artifacts(
        work_dir,
        dataset,
        projection.assigned_values,
        model,
        0,
        projection.strict_incorrect_all,
        projection.strict_incorrect_validation,
    )
    best_strict_all = projection.strict_incorrect_all
    best_iteration = 0

    if config.stop_on_zero and projection.strict_incorrect_all == 0:
        write_json(
            work_dir / "history.json",
            make_history_payload(config, best_iteration, best_strict_all, history),
        )
        return work_dir / "history.json", history

    for iteration in range(1, config.max_iterations + 1):
        train_loss = train_one_epoch(
            model,
            optimizer,
            dataset.inputs,
            dataset.current_targets(),
            dataset.training_indices,
            batch_size=config.batch_size,
            device=device,
            num_workers=config.num_workers,
        )
        validation_loss = evaluate_loss(
            model,
            dataset.inputs,
            dataset.current_targets(),
            dataset.validation_indices,
            batch_size=config.batch_size,
            device=device,
            num_workers=config.num_workers,
        )
        outputs = predict_score_matrices(
            model,
            dataset.inputs,
            batch_size=config.batch_size,
            device=device,
            num_workers=config.num_workers,
        )
        projection = dataset.project(outputs)
        history.append(
            {
                "phase": "iteration",
                "iteration": iteration,
                "train_loss": train_loss,
                "validation_loss": validation_loss,
                "strict_incorrect_all": projection.strict_incorrect_all,
                "strict_incorrect_validation": projection.strict_incorrect_validation,
            }
        )

        if projection.strict_incorrect_all < best_strict_all:
            best_strict_all = projection.strict_incorrect_all
            best_iteration = iteration
            _save_best_artifacts(
                work_dir,
                dataset,
                projection.assigned_values,
                model,
                iteration,
                projection.strict_incorrect_all,
                projection.strict_incorrect_validation,
            )

        if config.stop_on_zero and projection.strict_incorrect_all == 0:
            dataset.write_assignments(
                work_dir / "solution_assignments.json",
                projection.assigned_values,
                metadata={
                    "iteration": iteration,
                    "strict_incorrect_all": 0,
                    "strict_incorrect_validation": projection.strict_incorrect_validation,
                },
            )
            break

    write_json(
        work_dir / "history.json",
        make_history_payload(config, best_iteration, best_strict_all, history),
    )
    return work_dir / "history.json", history


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run the MapSeek-Functional pipeline.")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--dataset", type=Path, default=default_dataset_path())
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--seed", type=int, default=3407)
    parser.add_argument("--split-seed", type=int, default=42)
    parser.add_argument("--validation-ratio", type=float, default=0.01)
    parser.add_argument("--max-iterations", type=int, default=1000)
    parser.add_argument("--warm-start-epochs", type=int, default=0)
    parser.add_argument("--homogeneity", type=int, default=None)
    parser.add_argument("--batch-size", type=int, default=32)
    parser.add_argument("--learning-rate", type=float, default=1e-4)
    parser.add_argument("--weight-decay", type=float, default=0.0)
    parser.add_argument("--num-workers", type=int, default=0)
    parser.add_argument(
        "--stop-on-zero",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Stop when the rigid constraints are perfectly satisfied.",
    )
    parser.add_argument("--d-model", type=int, default=128)
    parser.add_argument("--num-layers", type=int, default=8)
    parser.add_argument("--num-heads", type=int, default=4)
    parser.add_argument("--feedforward-dim", type=int, default=256)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    config = FunctionalSearchConfig(
        work_dir=str(args.work_dir),
        dataset=str(args.dataset),
        device=args.device,
        seed=args.seed,
        split_seed=args.split_seed,
        validation_ratio=args.validation_ratio,
        max_iterations=args.max_iterations,
        warm_start_epochs=args.warm_start_epochs,
        homogeneity=args.homogeneity,
        batch_size=args.batch_size,
        learning_rate=args.learning_rate,
        weight_decay=args.weight_decay,
        num_workers=args.num_workers,
        stop_on_zero=args.stop_on_zero,
        d_model=args.d_model,
        num_layers=args.num_layers,
        num_heads=args.num_heads,
        feedforward_dim=args.feedforward_dim,
    )
    history_path, history = run_search(config)
    print(f"Saved functional run to {history_path}")
    if history:
        print(f"Last strict error count: {history[-1].get('strict_incorrect_all')}")


if __name__ == "__main__":
    main()
