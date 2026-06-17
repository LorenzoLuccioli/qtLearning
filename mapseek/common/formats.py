"""Shared artifact formats.

We use:

- JSON for the skip-pairing dataset
- JSON Lines (`.jsonl`) for generated symbolic formulas and evaluator outputs
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Iterable


def read_jsonl(path: str | Path) -> list[object]:
    """Read a JSON Lines file into a list of Python objects."""

    records: list[object] = []
    with Path(path).open("r", encoding="utf-8") as handle:
        for line_number, raw_line in enumerate(handle, start=1):
            line = raw_line.strip()
            if not line:
                continue
            try:
                records.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(
                    f"Invalid JSON on line {line_number} of {path}: {exc.msg}"
                ) from exc
    return records


def write_jsonl(path: str | Path, records: Iterable[object], *, append: bool = False) -> None:
    """Write records to a JSON Lines file."""

    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    mode = "a" if append else "w"
    with path.open(mode, encoding="utf-8") as handle:
        for record in records:
            handle.write(json.dumps(record, ensure_ascii=False) + "\n")


def read_formula_file(path: str | Path) -> list[str]:
    """Read formulas from a JSONL file."""

    formulas: list[str] = []
    for record in read_jsonl(path):
        if isinstance(record, str):
            formula = record
        elif isinstance(record, dict) and isinstance(record.get("formula"), str):
            formula = record["formula"]
        else:
            raise ValueError(
                f"Expected a JSON string or an object with a 'formula' field in {path}"
            )
        if formula:
            formulas.append(formula)
    return formulas


def write_formula_file(path: str | Path, formulas: Iterable[str], *, append: bool = False) -> None:
    """Write formulas using the public JSONL format."""

    write_jsonl(path, ({"formula": formula} for formula in formulas), append=append)


def read_evaluation_results(path: str | Path) -> list[dict[str, object]]:
    """Read evaluator outputs from a JSONL file."""

    results: list[dict[str, object]] = []
    for record in read_jsonl(path):
        if not isinstance(record, dict):
            raise ValueError(f"Expected JSON objects in {path}")
        if "formula" not in record or "distance" not in record:
            raise ValueError(f"Expected 'formula' and 'distance' fields in {path}")
        results.append(record)
    return results


def write_evaluation_results(
    path: str | Path,
    formulas: Iterable[str],
    distances: Iterable[int],
) -> None:
    """Write symbolic evaluator outputs as JSONL."""

    write_jsonl(
        path,
        (
            {"formula": formula, "distance": int(distance)}
            for formula, distance in zip(formulas, distances)
        ),
    )
