"""Built-in end-to-end smoke test for MapSeek-Symbolic."""

from __future__ import annotations

import argparse
import importlib.util
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from mapseek.common.formats import read_formula_file
from mapseek.common.paths import default_dataset_path, project_root

from .parallel_evaluator import evaluate_formulas, load_dataset


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run a minimal end-to-end smoke test.")
    parser.add_argument("--device", type=str, default="cpu")
    parser.add_argument("--num-workers", type=int, default=0)
    parser.add_argument("--keep-temp", action="store_true", default=False)
    return parser.parse_args()


def call(args: list[str], cwd: Path) -> None:
    command = [sys.executable, "-m", *args]
    result = subprocess.run(command, cwd=cwd, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"Smoke command failed: {' '.join(command)}")


def main() -> None:
    args = parse_args()
    if importlib.util.find_spec("torch") is None:
        raise RuntimeError(
            "Torch is required for the end-to-end smoke test. "
            "Install it first, for example with "
            "`python -m pip install --index-url https://download.pytorch.org/whl/cpu torch`."
        )
    repo_root = project_root()
    temp_root = Path(tempfile.mkdtemp(prefix="mapseek_symbolic_smoke_"))
    try:
        seed_file = temp_root / "seed.jsonl"
        model_dir = temp_root / "model"
        generated_file = temp_root / "generated.jsonl"

        call(
            [
                "mapseek.symbolic.generate_logical_formulas",
                "--output",
                str(seed_file),
                "--num-formulas",
                "64",
                "--min-length",
                "5",
                "--max-length",
                "40",
                "--depth",
                "2",
                "--seed",
                "11",
            ],
            cwd=repo_root,
        )

        dataset = load_dataset(default_dataset_path())
        formulas = read_formula_file(seed_file)[:8]
        distances = evaluate_formulas(formulas, dataset, num_workers=args.num_workers)
        if len(distances) != len(formulas):
            raise RuntimeError("Evaluator smoke test produced the wrong number of distances")

        call(
            [
                "mapseek.symbolic.model",
                "--input-file",
                str(seed_file),
                "--work-dir",
                str(model_dir),
                "--num-epochs",
                "1",
                "--validation-examples",
                "8",
                "--batch-size",
                "16",
                "--learning-rate",
                "1e-4",
                "--num-layers",
                "2",
                "--num-heads",
                "2",
                "--embedding-dim",
                "32",
                "--feedforward-dim",
                "64",
                "--device",
                args.device,
                "--seed",
                "11",
            ],
            cwd=repo_root,
        )

        call(
            [
                "mapseek.symbolic.generate_from_model",
                "--work-dir",
                str(model_dir),
                "--output",
                str(generated_file),
                "--num-samples",
                "16",
                "--batch-size",
                "8",
                "--device",
                args.device,
                "--seed",
                "12",
            ],
            cwd=repo_root,
        )

        generated = read_formula_file(generated_file)
        if len(generated) < 16:
            raise RuntimeError("Generator smoke test produced too few formulas")

        iterative_dir = temp_root / "iterative"
        call(
            [
                "mapseek.symbolic.iterative",
                "--initial-formulas",
                str(seed_file),
                "--work-dir",
                str(iterative_dir),
                "--dataset",
                str(default_dataset_path()),
                "--num-samples",
                "16",
                "--elite-size",
                "8",
                "--initial-elite-size",
                "8",
                "--max-iterations",
                "1",
                "--num-workers",
                str(args.num_workers),
                "--num-epochs",
                "1",
                "--validation-examples",
                "4",
                "--batch-size",
                "16",
                "--num-layers",
                "2",
                "--num-heads",
                "2",
                "--embedding-dim",
                "32",
                "--feedforward-dim",
                "64",
                "--generation-batch-size",
                "8",
                "--device",
                args.device,
                "--seed",
                "13",
            ],
            cwd=repo_root,
        )

        iteration_logs = sorted((iterative_dir / "iterations").glob("run_log_*.md"))
        if not iteration_logs:
            raise RuntimeError("Iterative smoke test did not write a run log")
        if not (iterative_dir / "iterations" / "elite_init.jsonl").exists():
            raise RuntimeError("Iterative smoke test did not save the initial elite formulas")

        print("MapSeek-Symbolic smoke test passed.")
    finally:
        if args.keep_temp:
            print(f"Kept temporary files in {temp_root}")
        else:
            shutil.rmtree(temp_root, ignore_errors=True)


if __name__ == "__main__":
    main()
