"""Random formula generation for MapSeek-Symbolic.

This module generates formulas in the symbolic language:

- variables: ``a, b, c, d, i``
- constants: ``0, 1, 2, 3``
- arithmetic operators: ``+`` and ``-``
- logical operators: ``∧`` and ``∨``
- comparison operators: ``<``, ``>``, ``=``
- formulas always end with ``% 3``
- whitespace-enriched notation is used by default
"""

from __future__ import annotations

import argparse
import json
import random
from dataclasses import asdict, dataclass
from pathlib import Path

from mapseek.common.formats import write_formula_file

VARIABLES = ["a", "b", "c", "d", "i"]
CONSTANTS = [0, 1, 2, 3]
ARITHMETIC_OPERATORS = ["+", "-"]
COMPARISON_OPERATORS = ["<", ">", "="]
LOGICAL_OPERATORS = ["∧", "∨"]


@dataclass(slots=True)
class GeneratorConfig:
    """Configuration for random formula generation."""

    depth: int = 4
    min_length: int = 5
    max_length: int = 60
    num_formulas: int = 1_000_000
    variable_probability: float = 0.7
    plus_probability: float = 0.5
    less_weight: float = 1.0
    greater_weight: float = 1.0
    equal_weight: float = 1.0
    and_probability: float = 0.5
    negation_probability: float = 0.05
    seed: int = 3407

    def validate(self) -> None:
        """Validate the public generator settings before a long run starts."""

        if self.depth < 0:
            raise ValueError("depth must be non-negative")
        if self.min_length <= 0 or self.max_length <= 0:
            raise ValueError("min_length and max_length must be positive")
        if self.min_length > self.max_length:
            raise ValueError("min_length cannot exceed max_length")
        if self.num_formulas <= 0:
            raise ValueError("num_formulas must be positive")
        for field_name in ("variable_probability", "plus_probability", "and_probability"):
            value = getattr(self, field_name)
            if not 0.0 <= value <= 1.0:
                raise ValueError(f"{field_name} must be between 0 and 1")
        if not 0.0 <= self.negation_probability < 1.0:
            raise ValueError("negation_probability must be in [0, 1)")
        for field_name in ("less_weight", "greater_weight", "equal_weight"):
            value = getattr(self, field_name)
            if value < 0.0:
                raise ValueError(f"{field_name} must be non-negative")
        if self.less_weight + self.greater_weight + self.equal_weight == 0.0:
            raise ValueError("at least one comparison weight must be positive")


class FormulaGenerator:
    """Recursive generator for the symbolic grammar."""

    def __init__(self, config: GeneratorConfig) -> None:
        self.config = config
        self.rng = random.Random(config.seed)

    def generate_item(self) -> str:
        if self.rng.random() < self.config.variable_probability:
            return self.rng.choice(VARIABLES)
        return str(self.rng.choice(CONSTANTS))

    def choose_arithmetic_operator(self) -> str:
        return "+" if self.rng.random() < self.config.plus_probability else "-"

    def choose_comparison_operator(self) -> str:
        total = (
            self.config.less_weight
            + self.config.greater_weight
            + self.config.equal_weight
        )
        draw = self.rng.random() * total
        if draw < self.config.less_weight:
            return "<"
        draw -= self.config.less_weight
        if draw < self.config.greater_weight:
            return ">"
        return "="

    def choose_logical_operator(self) -> str:
        return "∧" if self.rng.random() < self.config.and_probability else "∨"

    def generate_arithmetic_expr(self, depth: int) -> str:
        if depth <= 0 or self.rng.choice([True, False]):
            return self.generate_item()
        left = self.generate_arithmetic_expr(depth - 1)
        right = self.generate_arithmetic_expr(depth - 1)
        op = self.choose_arithmetic_operator()
        return f"({left} {op} {right})"

    def generate_comparison(self, depth: int) -> str:
        left = self.generate_arithmetic_expr(depth - 1)
        right = self.generate_arithmetic_expr(depth - 1)
        op = self.choose_comparison_operator()
        return f"({left} {op} {right})"

    def generate_logical_expr(self, depth: int) -> str:
        if depth <= 0:
            return self.generate_comparison(depth)

        draw = self.rng.random()
        if draw < self.config.negation_probability:
            return f"¬({self.generate_logical_expr(depth - 1)})"
        if draw < self.config.negation_probability + (1.0 - self.config.negation_probability) / 2.0:
            left = self.generate_logical_expr(depth - 1)
            right = self.generate_logical_expr(depth - 1)
            op = self.choose_logical_operator()
            return f"({left} {op} {right})"
        return self.generate_comparison(depth)

    def generate_formula_recursive(self, depth: int) -> str:
        if depth <= 0 or self.rng.random() < 0.5:
            return self.generate_logical_expr(depth)

        op = self.choose_arithmetic_operator()
        if self.rng.choice([True, False]):
            left = self.generate_arithmetic_expr(depth - 1)
            right = self.generate_logical_expr(depth - 1)
        else:
            left = self.generate_logical_expr(depth - 1)
            right = self.generate_arithmetic_expr(depth - 1)
        return f"({left} {op} {right})"

    def generate_formula(self) -> str:
        return f"({self.generate_formula_recursive(self.config.depth)}) % 3"


def generate_formulas(config: GeneratorConfig) -> list[str]:
    """Generate a sorted unique formula list using the provided configuration."""

    config.validate()
    generator = FormulaGenerator(config)
    formulas: set[str] = set()
    attempts = 0
    report_interval = 100_000
    next_report = report_interval
    max_attempts = config.num_formulas * 500

    while len(formulas) < config.num_formulas:
        attempts += 1
        if attempts > max_attempts:
            raise RuntimeError(
                "Formula generation hit the maximum number of attempts. "
                "Relax the length bounds or reduce the requested count."
            )

        formula = generator.generate_formula()
        if config.min_length <= len(formula) <= config.max_length:
            formulas.add(formula)
            if len(formulas) >= next_report:
                hit_rate = len(formulas) / attempts * 100.0
                print(
                    f"Generated {len(formulas):,}/{config.num_formulas:,} formulas "
                    f"(hit rate {hit_rate:.2f}%)"
                )
                next_report += report_interval

    return sorted(formulas)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Generate random symbolic formulas.")
    parser.add_argument("--output", type=Path, required=True, help="Output formula file (.jsonl recommended).")
    parser.add_argument("--config-output", type=Path, default=None, help="Optional JSON config dump.")
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--min-length", type=int, default=5)
    parser.add_argument("--max-length", type=int, default=60)
    parser.add_argument("--num-formulas", type=int, default=1_000_000)
    parser.add_argument("--variable-probability", type=float, default=0.7)
    parser.add_argument("--plus-probability", type=float, default=0.5)
    parser.add_argument("--less-weight", type=float, default=1.0)
    parser.add_argument("--greater-weight", type=float, default=1.0)
    parser.add_argument("--equal-weight", type=float, default=1.0)
    parser.add_argument("--and-probability", type=float, default=0.5)
    parser.add_argument("--negation-probability", type=float, default=0.05)
    parser.add_argument("--seed", type=int, default=3407)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    config = GeneratorConfig(
        depth=args.depth,
        min_length=args.min_length,
        max_length=args.max_length,
        num_formulas=args.num_formulas,
        variable_probability=args.variable_probability,
        plus_probability=args.plus_probability,
        less_weight=args.less_weight,
        greater_weight=args.greater_weight,
        equal_weight=args.equal_weight,
        and_probability=args.and_probability,
        negation_probability=args.negation_probability,
        seed=args.seed,
    )
    formulas = generate_formulas(config)
    write_formula_file(args.output, formulas)
    if args.config_output is not None:
        args.config_output.parent.mkdir(parents=True, exist_ok=True)
        args.config_output.write_text(json.dumps(asdict(config), indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
