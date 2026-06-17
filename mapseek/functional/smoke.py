"""Minimal end-to-end smoke test for MapSeek-Functional."""

from __future__ import annotations

import argparse
import importlib.util
import json
import shutil
import tempfile
from pathlib import Path

from mapseek.common.paths import default_dataset_path

from .search import FunctionalSearchConfig, run_search


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run a minimal functional smoke test.")
    parser.add_argument("--device", type=str, default="cpu")
    parser.add_argument("--keep-temp", action="store_true", default=False)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    if importlib.util.find_spec("torch") is None:
        raise RuntimeError(
            "Torch is required for the functional smoke test. "
            "Install it first, for example with "
            "`python -m pip install --index-url https://download.pytorch.org/whl/cpu torch`."
        )

    temp_root = Path(tempfile.mkdtemp(prefix="mapseek_functional_smoke_"))
    try:
        work_dir = temp_root / "functional"
        history_path, history = run_search(
            FunctionalSearchConfig(
                work_dir=str(work_dir),
                dataset=str(default_dataset_path()),
                device=args.device,
                seed=11,
                split_seed=11,
                validation_ratio=0.05,
                max_iterations=2,
                warm_start_epochs=1,
                batch_size=16,
                d_model=32,
                num_layers=2,
                num_heads=2,
                feedforward_dim=64,
            )
        )
        payload = json.loads(history_path.read_text(encoding="utf-8"))
        if not history:
            raise RuntimeError("Functional smoke test produced an empty history")
        if "history" not in payload or not payload["history"]:
            raise RuntimeError("Functional smoke test did not save history.json correctly")
        if "config" not in payload:
            raise RuntimeError("Functional smoke test did not save run config metadata")
        if not (work_dir / "best_assignments.json").exists():
            raise RuntimeError("Functional smoke test did not save best_assignments.json")
        print("MapSeek-Functional smoke test passed.")
    finally:
        if args.keep_temp:
            print(f"Kept temporary files in {temp_root}")
        else:
            shutil.rmtree(temp_root, ignore_errors=True)


if __name__ == "__main__":
    main()
