"""Shared dataset layer for MapSeek."""

from __future__ import annotations

import json
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .noncrossing import (
    Partition,
    canonicalize_partition,
    iter_noncrossing_partitions,
    largest_nonsingleton_element,
    skip_statistic,
)
from .paths import qt_path as canonical_qt_path


@dataclass(slots=True, frozen=True)
class SkipPairingFamily:
    """One bag in the skip-pairing dataset."""

    m: int
    skip: int
    distribution: dict[int, int]
    partitions: list[Partition]


@dataclass(slots=True, frozen=True)
class SkipPairingDataset:
    """Public skip-pairing dataset."""

    n: int
    k: int
    refined: bool
    families: list[SkipPairingFamily]

    @property
    def num_families(self) -> int:
        return len(self.families)

    @property
    def num_partitions(self) -> int:
        return sum(len(family.partitions) for family in self.families)


def load_qt_narayana(path: str | Path) -> dict[int, dict[int, dict[int, int]]]:
    """Load q,t-Narayana coefficients keyed by ``n``, then ``q``, then ``t``."""

    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    if "k" not in raw:
        raise ValueError(f"{path} is missing 'k'")
    data = raw.get("data")
    if not isinstance(data, list):
        raise ValueError(f"{path} is missing a 'data' array")

    coeffs: dict[int, dict[int, dict[int, int]]] = {}
    for entry in data:
        if not isinstance(entry, dict):
            raise ValueError(f"{path} contains a non-object data entry")
        n_value = int(entry["n"])
        per_skip: dict[int, dict[int, int]] = defaultdict(dict)
        for term in entry.get("terms", []):
            if not isinstance(term, list) or len(term) != 3:
                raise ValueError(f"{path} contains an invalid term for n={n_value}")
            skip_value, partner_value, count = map(int, term)
            per_skip.setdefault(skip_value, {})[partner_value] = count
        coeffs[n_value] = {
            int(skip_value): dict(sorted(beta_dist.items()))
            for skip_value, beta_dist in sorted(per_skip.items())
        }
    return coeffs


def _diff_qt(
    current: dict[int, dict[int, int]],
    previous: dict[int, dict[int, int]] | None,
) -> dict[int, dict[int, int]]:
    previous = previous or {}
    out: dict[int, dict[int, int]] = {}
    for skip_value in sorted(set(current) | set(previous)):
        beta_dist: dict[int, int] = {}
        for beta in sorted(set(current.get(skip_value, {})) | set(previous.get(skip_value, {}))):
            value = int(current.get(skip_value, {}).get(beta, 0)) - int(previous.get(skip_value, {}).get(beta, 0))
            if value < 0:
                raise ValueError(
                    f"Negative q,t-Narayana coefficient after differencing at skip={skip_value}, value={beta}"
                )
            if value:
                beta_dist[int(beta)] = int(value)
        if beta_dist:
            out[int(skip_value)] = beta_dist
    return out


def build_skip_pairing_dataset_payload(
    n: int,
    *,
    k: int = 3,
    refined: bool = True,
    qt_path: str | Path | None = None,
) -> dict[str, Any]:
    """Build a skip-pairing dataset using the public JSON format."""

    if k < 1 or n < k:
        raise ValueError("Expected n >= k >= 1")
    if refined and k == 1:
        raise ValueError("The refined skip-pairing dataset requires k >= 2")

    qt_file = Path(qt_path) if qt_path is not None else canonical_qt_path(n, k)
    qt = load_qt_narayana(qt_file)
    if n not in qt:
        raise ValueError(f"No q,t-Narayana coefficients for n={n} in {qt_file}")

    partitions_by_key: dict[tuple[int, ...], list[Partition]] = defaultdict(list)
    for partition in iter_noncrossing_partitions(n, k):
        skip_value = skip_statistic(partition)
        if refined:
            key = (largest_nonsingleton_element(partition), skip_value)
        else:
            key = (skip_value,)
        partitions_by_key[key].append(partition)

    families: list[dict[str, Any]] = []
    total_expected = 0
    total_observed = 0

    if refined:
        expected_by_key: dict[tuple[int, int], dict[int, int]] = {}
        for m in range(k, n + 1):
            diff = _diff_qt(qt[m], qt.get(m - 1))
            for skip_value, beta_dist in diff.items():
                expected_by_key[(m, skip_value)] = dict(beta_dist)
    else:
        expected_by_key = {(skip_value,): dict(beta_dist) for skip_value, beta_dist in qt[n].items()}

    for key in sorted(set(expected_by_key) | set(partitions_by_key)):
        expected_distribution = expected_by_key.get(key, {})
        partitions = partitions_by_key.get(key, [])
        observed_count = len(partitions)
        expected_count = sum(expected_distribution.values())
        if observed_count != expected_count:
            raise ValueError(
                f"Observed {observed_count} partitions but expected {expected_count} for key {key}"
            )

        total_expected += expected_count
        total_observed += observed_count

        if refined:
            m_value, skip_value = key
            families.append(
                {
                    "m": int(m_value),
                    "skip": int(skip_value),
                    "count": int(observed_count),
                    "distribution": {str(value): int(count) for value, count in sorted(expected_distribution.items())},
                    "partitions": [
                        [[int(x) for x in block] for block in partition]
                        for partition in partitions
                    ],
                }
            )
        else:
            (skip_value,) = key
            families.append(
                {
                    "skip": int(skip_value),
                    "count": int(observed_count),
                    "distribution": {str(value): int(count) for value, count in sorted(expected_distribution.items())},
                    "partitions": [
                        [[int(x) for x in block] for block in partition]
                        for partition in partitions
                    ],
                }
            )

    families.sort(key=lambda family: (family.get("m", 0), family["skip"]))
    return {
        "problem": "noncrossing",
        "k": int(k),
        "n": int(n),
        "refined": bool(refined),
        "given_stat": "skip",
        "grouping": ["m", "skip"] if refined else ["skip"],
        "qt_source": qt_file.name,
        "summary": {
            "n_families": int(len(families)),
            "total_partitions": int(total_observed),
        },
        "families": families,
    }


def load_skip_pairing_dataset(path: str | Path) -> SkipPairingDataset:
    """Load the canonical skip-pairing dataset."""

    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    families_raw = raw.get("families")
    if not isinstance(families_raw, list):
        raise ValueError(f"{path} is missing a 'families' array")

    families: list[SkipPairingFamily] = []
    for family in families_raw:
        if not isinstance(family, dict):
            raise ValueError(f"{path} contains a non-object family")
        partitions_raw = family.get("partitions")
        distribution_raw = family.get("distribution")
        if not isinstance(partitions_raw, list) or not isinstance(distribution_raw, dict):
            raise ValueError(f"{path} family is missing 'partitions' or 'distribution'")
        families.append(
            SkipPairingFamily(
                m=int(family.get("m", 0)),
                skip=int(family["skip"]),
                distribution={int(key): int(value) for key, value in distribution_raw.items()},
                partitions=[canonicalize_partition(partition) for partition in partitions_raw],
            )
        )

    return SkipPairingDataset(
        n=int(raw["n"]),
        k=int(raw["k"]),
        refined=bool(raw.get("refined", False)),
        families=families,
    )
