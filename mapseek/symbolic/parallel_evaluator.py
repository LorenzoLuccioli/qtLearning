"""Vectorized formula evaluation for the symbolic skip-pairing benchmark."""

from __future__ import annotations

import argparse
import ast
import multiprocessing as mp
import warnings
from dataclasses import dataclass
from pathlib import Path
from types import CodeType
from typing import Any

import numpy as np

from mapseek.common.datasets import load_skip_pairing_dataset
from mapseek.common.formats import read_formula_file, write_evaluation_results
from mapseek.common.noncrossing import partition_to_symbolic_quadruple
from mapseek.common.paths import default_dataset_path

FAILED_DISTANCE = 10**18


class FormulaTransformer(ast.NodeTransformer):
    """Rewrite Python boolean operators to NumPy-friendly short-circuit expressions."""

    def visit_BoolOp(self, node: ast.BoolOp) -> ast.AST:
        self.generic_visit(node)
        values = node.values
        result = values[0]

        if isinstance(node.op, ast.And):
            for value in values[1:]:
                result = ast.Call(
                    func=ast.Name(id="where", ctx=ast.Load()),
                    args=[result, value, result],
                    keywords=[],
                )
        elif isinstance(node.op, ast.Or):
            for value in values[1:]:
                result = ast.Call(
                    func=ast.Name(id="where", ctx=ast.Load()),
                    args=[result, result, value],
                    keywords=[],
                )
        return result

    def visit_UnaryOp(self, node: ast.UnaryOp) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.op, ast.Not):
            return ast.Call(
                func=ast.Name(id="logical_not", ctx=ast.Load()),
                args=[node.operand],
                keywords=[],
            )
        return node

    def visit_Call(self, node: ast.Call) -> ast.AST:
        self.generic_visit(node)
        if isinstance(node.func, ast.Name) and node.func.id == "int" and node.args:
            return node.args[0]
        return node


def formula_to_python_source(formula: str) -> str:
    """Translate symbolic syntax into a Python expression tree syntax."""

    return (
        formula.replace("∧", " and ")
        .replace("∨", " or ")
        .replace("=", "==")
        .replace("¬", "not ")
    )


def compile_formula(formula: str) -> CodeType | None:
    """Compile a symbolic formula into a NumPy-evaluable Python code object."""

    rewritten = formula_to_python_source(formula)
    try:
        tree = ast.parse(rewritten, mode="eval")
        tree = FormulaTransformer().visit(tree)
        ast.fix_missing_locations(tree)
        return compile(tree, filename="<formula>", mode="eval")
    except Exception:
        return None


@dataclass(slots=True)
class BagSlice:
    """A contiguous slice of the flattened quadruple arrays for one dataset bag."""

    start: int
    end: int
    target_histogram: dict[int, int]


@dataclass(slots=True)
class FlattenedDataset:
    """Flattened representation of the skip-pairing dataset.

    All quadruples from all bags are concatenated into four aligned arrays
    `a`, `b`, `c`, and `d`. The `bags` field records which row range belongs
    to each original bag together with its target histogram.
    """

    a: np.ndarray
    b: np.ndarray
    c: np.ndarray
    d: np.ndarray
    bags: list[BagSlice]
    n: int = 14


def load_dataset(dataset_path: str | Path, n: int = 14) -> FlattenedDataset:
    """Load the public skip-pairing dataset into vectorized NumPy arrays."""

    all_a: list[np.ndarray] = []
    all_b: list[np.ndarray] = []
    all_c: list[np.ndarray] = []
    all_d: list[np.ndarray] = []
    bags: list[BagSlice] = []
    current_index = 0

    dataset = load_skip_pairing_dataset(dataset_path)
    if dataset.n != n:
        raise ValueError(f"Expected n={n} dataset, found n={dataset.n}")

    for family in dataset.families:
        quadruples = [
            partition_to_symbolic_quadruple(partition)
            for partition in family.partitions
        ]
        target_histogram = family.distribution
        if quadruples:
            array = np.asarray(quadruples, dtype=np.int32)
            count = int(array.shape[0])
            all_a.append(array[:, 0])
            all_b.append(array[:, 1])
            all_c.append(array[:, 2])
            all_d.append(array[:, 3])
            bags.append(
                BagSlice(
                    start=current_index,
                    end=current_index + count,
                    target_histogram=target_histogram,
                )
            )
            current_index += count
        else:
            bags.append(
                BagSlice(
                    start=current_index,
                    end=current_index,
                    target_histogram=target_histogram,
                )
            )

    if all_a:
        a = np.concatenate(all_a).reshape(-1, 1)
        b = np.concatenate(all_b).reshape(-1, 1)
        c = np.concatenate(all_c).reshape(-1, 1)
        d = np.concatenate(all_d).reshape(-1, 1)
    else:
        a = np.zeros((0, 1), dtype=np.int32)
        b = np.zeros((0, 1), dtype=np.int32)
        c = np.zeros((0, 1), dtype=np.int32)
        d = np.zeros((0, 1), dtype=np.int32)

    return FlattenedDataset(a=a, b=b, c=c, d=d, bags=bags, n=dataset.n)


def evaluate_compiled_formula(code: Any, dataset: FlattenedDataset) -> int:
    """Evaluate a compiled formula and return total histogram distance."""

    i = np.arange(1, dataset.n + 1, dtype=np.int32)
    total_items = dataset.a.shape[0]
    result = eval(
        code,
        {"__builtins__": {}, "where": np.where, "logical_not": np.logical_not},
        {"a": dataset.a, "b": dataset.b, "c": dataset.c, "d": dataset.d, "i": i},
    )
    # Every formula is interpreted across all `i = 1, ..., n` values and then
    # summed to obtain the statistic value for each quadruple in the bag.
    values = np.sum(np.broadcast_to(result, (total_items, dataset.n)), axis=1)

    total_distance = 0
    for bag in dataset.bags:
        if bag.start == bag.end:
            total_distance += sum(bag.target_histogram.values())
            continue
        bag_values = values[bag.start : bag.end]
        unique, counts = np.unique(bag_values, return_counts=True)
        predicted_histogram = dict(zip(unique.tolist(), counts.tolist()))
        keys = set(bag.target_histogram) | set(predicted_histogram)
        total_distance += sum(
            abs(predicted_histogram.get(key, 0) - bag.target_histogram.get(key, 0))
            for key in keys
        )
    return int(total_distance)


def evaluate_formula(formula: str, dataset: FlattenedDataset) -> int:
    """Evaluate a single formula, returning a large sentinel on failure."""

    code = compile_formula(formula)
    if code is None:
        return FAILED_DISTANCE
    try:
        return evaluate_compiled_formula(code, dataset)
    except Exception:
        return FAILED_DISTANCE


_DATASET: FlattenedDataset | None = None


def _init_worker(dataset: FlattenedDataset) -> None:
    global _DATASET
    _DATASET = dataset


def _evaluate_formula_worker(item: tuple[int, str]) -> tuple[int, int]:
    index, formula = item
    assert _DATASET is not None
    return index, evaluate_formula(formula, _DATASET)


def pick_mp_start_method() -> str:
    """Pick a multiprocessing start method that works across platforms.

    `fork` is faster for the large read-only dataset on Linux/macOS. On
    platforms without `fork`, we fall back to `spawn`.
    """

    if hasattr(mp, "get_all_start_methods") and "fork" in mp.get_all_start_methods():
        return "fork"
    return "spawn"


def evaluate_formulas(
    formulas: list[str],
    dataset: FlattenedDataset,
    num_workers: int = 0,
) -> list[int]:
    """Evaluate many formulas, optionally in parallel."""

    warnings.filterwarnings("ignore", category=SyntaxWarning)

    if num_workers <= 1:
        return [evaluate_formula(formula, dataset) for formula in formulas]

    ctx = mp.get_context(pick_mp_start_method())
    chunk_size = max(1, len(formulas) // (num_workers * 4))
    with ctx.Pool(
        processes=num_workers,
        initializer=_init_worker,
        initargs=(dataset,),
    ) as pool:
        ordered = pool.map(
            _evaluate_formula_worker,
            list(enumerate(formulas)),
            chunksize=chunk_size,
        )
    ordered.sort(key=lambda pair: pair[0])
    return [distance for _, distance in ordered]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Evaluate symbolic formulas on the refined skip-pairing dataset.")
    parser.add_argument("--formulas", type=Path, required=True, help="Input formula file (.jsonl recommended).")
    parser.add_argument("--output", type=Path, required=True, help="Output evaluation file (.jsonl recommended).")
    parser.add_argument("--dataset", type=Path, default=default_dataset_path())
    parser.add_argument("--n", type=int, default=14)
    parser.add_argument("--num-workers", type=int, default=0, help="Use 0 or 1 for serial evaluation.")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    formulas = read_formula_file(args.formulas)
    dataset = load_dataset(args.dataset, n=args.n)
    distances = evaluate_formulas(formulas, dataset, num_workers=args.num_workers)
    write_evaluation_results(args.output, formulas, distances)


if __name__ == "__main__":
    main()
