"""CLI for generating q,t-Narayana reference data."""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path


@dataclass(frozen=True)
class PathInfo:
    area_under: int
    vertices: frozenset[tuple[int, int]]
    heights: tuple[int, ...]
    verticals: tuple[int, ...]


def path_info_from_steps(steps: list[bool]) -> PathInfo:
    """Return the path metadata used to compute area and bounce."""

    x = 0
    y = 0
    area_under = 0
    heights: list[int] = []
    verticals: list[int] = []
    vertices = {(0, 0)}
    for step in steps:
        if step:
            verticals.append(x)
            y += 1
        else:
            heights.append(y)
            area_under += y
            x += 1
        vertices.add((x, y))
    return PathInfo(
        area_under=area_under,
        vertices=frozenset(vertices),
        heights=tuple(heights),
        verticals=tuple(verticals),
    )


def generate_paths(width: int, height: int) -> list[PathInfo]:
    """Enumerate all North-East lattice paths in a width-by-height rectangle."""

    total = width + height
    paths: list[PathInfo] = []
    for north_positions in combinations(range(total), height):
        steps = [False] * total
        for idx in north_positions:
            steps[idx] = True
        paths.append(path_info_from_steps(steps))
    return paths


def bounce(u_heights: tuple[int, ...], l_verticals: tuple[int, ...], width: int, height: int) -> int:
    """Return the bounce statistic used in the rectangular polyomino model."""

    if width == 0 or height == 0:
        return 0

    x = 1
    y = 0
    weight = 1
    total = 0
    fuel = width + height + 2

    for _ in range(fuel):
        if x >= width and y >= height:
            break

        next_y = u_heights[x - 1] if 0 < x <= width else y
        next_x = l_verticals[next_y - 1] if 0 < next_y <= height else x
        if next_x == x and next_y == y:
            break

        total += (next_y - y) * weight + (next_x - x) * weight
        x, y = next_x, next_y
        weight += 1

    return total


def narayana_terms(k: int, n: int) -> list[list[int]]:
    """Return the `[q_exp, t_exp, coeff]` terms for fixed `k` and `n`."""

    height = n - k + 1
    upper_paths = generate_paths(k, height)
    lower_paths = generate_paths(k, height)
    endpoints = {(0, 0), (k, height)}
    shift = n

    counts: dict[tuple[int, int], int] = {}
    for upper in upper_paths:
        for lower in lower_paths:
            if upper.area_under < lower.area_under:
                continue
            if (upper.vertices & lower.vertices) != endpoints:
                continue

            area = upper.area_under - lower.area_under - shift
            bounce_value = bounce(upper.heights, lower.verticals, k, height) - shift
            key = (bounce_value, area)
            counts[key] = counts.get(key, 0) + 1

    terms = [
        [int(q_exp), int(t_exp), int(coeff)]
        for (q_exp, t_exp), coeff in counts.items()
    ]
    terms.sort(key=lambda term: (term[0] + term[1], term[0]))
    return terms


def build_qt_narayana_payload(n_max: int, *, k: int = 3) -> dict[str, object]:
    """Build the bundled q,t-Narayana reference payload."""

    if k < 1 or n_max < k:
        raise ValueError("Expected n_max >= k >= 1")

    data = []
    for n in range(k, n_max + 1):
        data.append({"n": int(n), "terms": narayana_terms(k, n)})

    return {
        "problem": "noncrossing",
        "k": int(k),
        "n_min": int(k),
        "n_max": int(n_max),
        "variables": ["q", "t"],
        "data": data,
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Build q,t-Narayana polynomials.")
    parser.add_argument("--n-max", type=int, default=14, help="Maximum n to include (default: 14).")
    parser.add_argument(
        "--k",
        type=int,
        default=3,
        help="Parameter k.",
    )
    parser.add_argument("--output", type=Path, required=True, help="Output JSON path.")
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    payload = build_qt_narayana_payload(args.n_max, k=args.k)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
