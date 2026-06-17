"""Iterative deep-CEM loop for MapSeek-Symbolic."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import subprocess
import sys
from dataclasses import asdict, dataclass
from pathlib import Path

from mapseek.common.formats import read_formula_file, write_formula_file
from mapseek.common.paths import default_dataset_path, ensure_dir, project_root

from .parallel_evaluator import FAILED_DISTANCE, evaluate_formulas, load_dataset


@dataclass(slots=True)
class IterativeConfig:
    """Configuration for the outer symbolic-search loop."""

    initial_formulas: str
    work_dir: str
    dataset: str
    n: int = 14
    num_samples: int = 1_000_000
    elite_size: int = 50_000
    initial_elite_size: int = 50_000
    max_iterations: int = 10
    num_workers: int = 0
    num_epochs: int = 60
    validation_examples: int = 1000
    batch_size: int = 2048
    learning_rate: float = 5e-5
    weight_decay: float = 0.001
    num_layers: int = 4
    num_heads: int = 8
    embedding_dim: int = 256
    feedforward_dim: int = 256
    generation_batch_size: int = 4096
    temperature: float = 1.2
    top_k: int = -1
    device: str = "auto"
    seed: int = 3407
    stop_on_zero: bool = True

def filter_top_formulas(
    formulas: list[str],
    distances: list[int],
    top_k: int,
) -> tuple[list[str], dict[str, int]]:
    """Keep the lowest-distance formulas and return summary statistics."""

    pairs = sorted(zip(formulas, distances), key=lambda pair: pair[1])
    kept = pairs[: min(top_k, len(pairs))]
    stats = {
        "best_distance": int(kept[0][1]) if kept else FAILED_DISTANCE,
        "worst_kept_distance": int(kept[-1][1]) if kept else FAILED_DISTANCE,
        "num_kept": len(kept),
    }
    return [formula for formula, _ in kept], stats


def write_run_log(
    path: Path,
    config: IterativeConfig,
    iteration_rows: list[dict[str, int | str]],
) -> None:
    """Write a compact markdown log for a deep-CEM run."""

    lines = [
        "# MapSeek-Symbolic Run Log",
        "",
        "## Configuration",
        "",
        "```json",
        json.dumps(asdict(config), indent=2),
        "```",
        "",
        "## Iterations",
        "",
        "| Iteration | Best Distance | Worst Kept Distance | Formulas Kept |",
        "|-----------|---------------|---------------------|---------------|",
    ]
    for row in iteration_rows:
        lines.append(
            f"| {row['iteration']} | {row['best_distance']} | {row['worst_kept_distance']} | {row['num_kept']} |"
        )
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def call_module(module: str, args: list[str], cwd: Path) -> None:
    """Run one of the package CLIs using the current Python interpreter."""

    command = [sys.executable, "-m", module, *args]
    result = subprocess.run(command, cwd=cwd, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"Command failed: {' '.join(command)}")


def run_search(config: IterativeConfig) -> tuple[Path, list[dict[str, int | str]]]:
    """Run the symbolic deep-CEM loop and return the log path plus summary rows."""

    work_dir = ensure_dir(config.work_dir)
    iteration_dir = ensure_dir(work_dir / "iterations")
    dataset = load_dataset(config.dataset, n=config.n)
    run_log_path = iteration_dir / f"run_log_{dt.datetime.now().strftime('%Y%m%d_%H%M%S')}.md"
    iteration_rows: list[dict[str, int | str]] = []

    initial_formulas = read_formula_file(Path(config.initial_formulas))
    initial_distances = evaluate_formulas(initial_formulas, dataset, num_workers=config.num_workers)
    elite_formulas, stats = filter_top_formulas(
        initial_formulas,
        initial_distances,
        top_k=config.initial_elite_size,
    )
    current_formulas_path = iteration_dir / "elite_init.jsonl"
    write_formula_file(current_formulas_path, elite_formulas)
    iteration_rows.append({"iteration": 0, **stats})
    write_run_log(run_log_path, config, iteration_rows)

    if config.stop_on_zero and stats["best_distance"] == 0:
        return run_log_path, iteration_rows

    for iteration in range(1, config.max_iterations + 1):
        call_module(
            "mapseek.symbolic.model",
            [
                "--input-file",
                str(current_formulas_path),
                "--work-dir",
                str(work_dir),
                "--num-epochs",
                str(config.num_epochs),
                "--validation-examples",
                str(config.validation_examples),
                "--batch-size",
                str(config.batch_size),
                "--learning-rate",
                str(config.learning_rate),
                "--weight-decay",
                str(config.weight_decay),
                "--num-layers",
                str(config.num_layers),
                "--num-heads",
                str(config.num_heads),
                "--embedding-dim",
                str(config.embedding_dim),
                "--feedforward-dim",
                str(config.feedforward_dim),
                "--device",
                config.device,
                "--seed",
                str(config.seed),
            ],
            cwd=project_root(),
        )

        generated_path = iteration_dir / f"generated_iter_{iteration}.jsonl"
        if generated_path.exists():
            generated_path.unlink()
        call_module(
            "mapseek.symbolic.generate_from_model",
            [
                "--work-dir",
                str(work_dir),
                "--output",
                str(generated_path),
                "--num-samples",
                str(config.num_samples),
                "--batch-size",
                str(config.generation_batch_size),
                "--temperature",
                str(config.temperature),
                "--top-k",
                str(config.top_k),
                "--device",
                config.device,
                "--seed",
                str(config.seed + iteration),
            ],
            cwd=project_root(),
        )

        generated_formulas = read_formula_file(generated_path)
        distances = evaluate_formulas(generated_formulas, dataset, num_workers=config.num_workers)
        elite_formulas, stats = filter_top_formulas(
            generated_formulas,
            distances,
            top_k=config.elite_size,
        )
        current_formulas_path = iteration_dir / f"elite_iter_{iteration}.jsonl"
        write_formula_file(current_formulas_path, elite_formulas)
        iteration_rows.append({"iteration": iteration, **stats})
        write_run_log(run_log_path, config, iteration_rows)

        if config.stop_on_zero and stats["best_distance"] == 0:
            break

    return run_log_path, iteration_rows


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run the MapSeek-Symbolic deep-CEM loop.")
    parser.add_argument("--initial-formulas", type=Path, required=True, help="Initial formula file (.jsonl recommended).")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--dataset", type=Path, default=default_dataset_path())
    parser.add_argument("--n", type=int, default=14)
    parser.add_argument("--num-samples", type=int, default=1_000_000)
    parser.add_argument("--elite-size", type=int, default=50_000)
    parser.add_argument("--initial-elite-size", type=int, default=50_000)
    parser.add_argument("--max-iterations", type=int, default=10)
    parser.add_argument("--num-workers", type=int, default=0)
    parser.add_argument("--num-epochs", type=int, default=60)
    parser.add_argument("--validation-examples", type=int, default=1000)
    parser.add_argument("--batch-size", type=int, default=2048)
    parser.add_argument("--learning-rate", type=float, default=5e-5)
    parser.add_argument("--weight-decay", type=float, default=0.001)
    parser.add_argument("--num-layers", type=int, default=4)
    parser.add_argument("--num-heads", type=int, default=8)
    parser.add_argument("--embedding-dim", type=int, default=256)
    parser.add_argument("--feedforward-dim", type=int, default=256)
    parser.add_argument("--generation-batch-size", type=int, default=4096)
    parser.add_argument("--temperature", type=float, default=1.2)
    parser.add_argument("--top-k", type=int, default=-1)
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--seed", type=int, default=3407)
    parser.add_argument(
        "--stop-on-zero",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Stop early when an elite set reaches distance 0.",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    config = IterativeConfig(
        initial_formulas=str(args.initial_formulas),
        work_dir=str(args.work_dir),
        dataset=str(args.dataset),
        n=args.n,
        num_samples=args.num_samples,
        elite_size=args.elite_size,
        initial_elite_size=args.initial_elite_size,
        max_iterations=args.max_iterations,
        num_workers=args.num_workers,
        num_epochs=args.num_epochs,
        validation_examples=args.validation_examples,
        batch_size=args.batch_size,
        learning_rate=args.learning_rate,
        weight_decay=args.weight_decay,
        num_layers=args.num_layers,
        num_heads=args.num_heads,
        embedding_dim=args.embedding_dim,
        feedforward_dim=args.feedforward_dim,
        generation_batch_size=args.generation_batch_size,
        temperature=args.temperature,
        top_k=args.top_k,
        device=args.device,
        seed=args.seed,
        stop_on_zero=args.stop_on_zero,
    )
    run_search(config)


if __name__ == "__main__":
    main()
