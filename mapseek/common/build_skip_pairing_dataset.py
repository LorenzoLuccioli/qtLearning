"""CLI for generating the public skip-pairing dataset."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from .datasets import build_skip_pairing_dataset_payload


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Build a skip-pairing dataset in the public MapSeek format.")
    parser.add_argument("--n", type=int, default=14, help="Partition size n (default: 14).")
    parser.add_argument(
        "--k",
        type=int,
        default=3,
        help="Parameter k.",
    )
    parser.add_argument(
        "--refined",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Group families by (m, skip) instead of only skip.",
    )
    parser.add_argument(
        "--qt",
        type=Path,
        default=None,
        help="q,t-Narayana JSON file. Defaults to the canonical qt_narayana_n{n}_k{k}.json path.",
    )
    parser.add_argument("--output", type=Path, required=True, help="Output dataset JSON path.")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    payload = build_skip_pairing_dataset_payload(
        args.n,
        k=args.k,
        refined=args.refined,
        qt_path=args.qt,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
