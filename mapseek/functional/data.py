"""Dataset and projection logic for MapSeek-Functional."""

from __future__ import annotations

import json
import random
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

import torch

from mapseek.common.datasets import load_skip_pairing_dataset
from mapseek.common.noncrossing import (
    Partition,
    candidate_value,
    canonicalize_partition,
    leap_statistic,
    mag_statistic,
    min_max_nonsingleton,
    skew_statistic,
    shift_nonsingleton_blocks,
)

NamedStatistic = Callable[[Partition], int]
NAMED_STATISTICS: dict[str, NamedStatistic] = {
    "candidate": candidate_value,
    "mag": mag_statistic,
    "leap": leap_statistic,
    "skew": skew_statistic,
}


def partition_to_adjacency(partition: Partition, n: int) -> torch.Tensor:
    """Return the partition block-adjacency matrix used by the paper."""

    matrix = torch.zeros((n, n), dtype=torch.float32)
    for block in partition:
        for i in block:
            for j in block:
                matrix[i - 1, j - 1] = 1.0
    return matrix


def candidate_target_matrix(partition: Partition, n: int) -> torch.Tensor:
    """Return the heuristic warm-start matrix for the functional pipeline."""

    matrix = torch.zeros((n, n), dtype=torch.float32)
    nonlargest = sorted(
        value
        for block in partition
        if len(block) > 1
        for value in block[:-1]
    )
    for index, value in enumerate(nonlargest, start=1):
        length = value - index
        if length > 0:
            matrix[value - 1, :length] = 1.0
    return matrix


def top_k_matrix(output: torch.Tensor, k: int) -> torch.Tensor:
    """Return a binary mask with ones at the top-``k`` entries of ``output``."""

    if k <= 0:
        return torch.zeros_like(output)
    flat = output.reshape(-1)
    _, top_indices = flat.topk(k)
    mask = torch.zeros_like(flat)
    mask[top_indices] = 1.0
    return mask.reshape_as(output)


def assign_family(predictions: list[float], distribution: dict[int, int]) -> tuple[list[int], int]:
    """Assign values to a family by sorted order and return rounding mismatches."""

    sorted_indices = sorted(range(len(predictions)), key=predictions.__getitem__)
    target_values = [value for value, count in sorted(distribution.items()) for _ in range(count)]
    rounded_sorted = [round(predictions[index]) for index in sorted_indices]
    errors = sum(predicted != target for predicted, target in zip(rounded_sorted, target_values))

    assignments = [0] * len(predictions)
    for index, value in zip(sorted_indices, target_values):
        assignments[index] = int(value)
    return assignments, errors


def _count_validation_errors(
    predictions: list[float],
    distribution: dict[int, int],
    indices: tuple[int, ...],
    validation_mask: list[bool],
) -> int:
    sorted_indices = sorted(range(len(predictions)), key=predictions.__getitem__)
    target_values = [value for value, count in sorted(distribution.items()) for _ in range(count)]
    rounded_sorted = [round(predictions[index]) for index in sorted_indices]
    mismatches = [predicted != target for predicted, target in zip(rounded_sorted, target_values)]
    return sum(
        int(mismatch)
        for mismatch, local_index in zip(mismatches, sorted_indices)
        if validation_mask[indices[local_index]]
    )


def _shift_distribution(distribution: dict[int, int], delta: int) -> dict[int, int]:
    shifted: dict[int, int] = {}
    for value, count in distribution.items():
        new_value = int(value) + int(delta)
        if new_value < 0:
            raise ValueError(f"Homogeneity shift produced negative value {new_value}")
        shifted[new_value] = shifted.get(new_value, 0) + int(count)
    return shifted


def _subtract_distribution(total: dict[int, int], to_remove: dict[int, int]) -> dict[int, int]:
    output: dict[int, int] = {}
    for key in sorted(set(total) | set(to_remove)):
        count = int(total.get(key, 0)) - int(to_remove.get(key, 0))
        if count < 0:
            raise ValueError(f"Homogeneity constraints inconsistent at value {key}")
        if count:
            output[int(key)] = int(count)
    return output


class _FlowEdge:
    __slots__ = ("to", "rev", "cap")

    def __init__(self, to: int, rev: int, cap: int) -> None:
        self.to = to
        self.rev = rev
        self.cap = cap


def _max_flow(num_nodes: int, edges: list[tuple[int, int, int]]) -> int:
    graph: list[list[_FlowEdge]] = [[] for _ in range(num_nodes)]

    def add_edge(u: int, v: int, cap: int) -> None:
        graph[u].append(_FlowEdge(v, len(graph[v]), cap))
        graph[v].append(_FlowEdge(u, len(graph[u]) - 1, 0))

    for u, v, cap in edges:
        add_edge(u, v, cap)

    flow = 0
    while True:
        level = [-1] * num_nodes
        queue = [0]
        level[0] = 0
        for node in queue:
            for edge in graph[node]:
                if edge.cap > 0 and level[edge.to] < 0:
                    level[edge.to] = level[node] + 1
                    queue.append(edge.to)
        if level[-1] < 0:
            break

        pointers = [0] * num_nodes

        def dfs(node: int, pushed: int) -> int:
            if node == num_nodes - 1 or pushed == 0:
                return pushed
            while pointers[node] < len(graph[node]):
                edge = graph[node][pointers[node]]
                if edge.cap > 0 and level[edge.to] == level[node] + 1:
                    amount = dfs(edge.to, min(pushed, edge.cap))
                    if amount > 0:
                        edge.cap -= amount
                        graph[edge.to][edge.rev].cap += amount
                        return amount
                pointers[node] += 1
            return 0

        while True:
            pushed = dfs(0, 1 << 30)
            if pushed == 0:
                break
            flow += pushed

    return flow


@dataclass(slots=True, frozen=True)
class FunctionalFamily:
    """One `(m, skip)` family in the refined paper dataset."""

    m: int
    skip: int
    distribution: dict[int, int]
    indices: tuple[int, ...]


@dataclass(slots=True)
class ProjectionResult:
    """Outcome of one projection step."""

    weak_targets: torch.Tensor
    assigned_values: list[int]
    strict_incorrect_all: int
    strict_incorrect_validation: int


class FunctionalDataset:
    """Canonical dataset view for the functional pipeline."""

    def __init__(
        self,
        dataset_path: str | Path,
        *,
        validation_ratio: float = 0.01,
        split_seed: int = 42,
        homogeneity: int | None = None,
    ) -> None:
        shared = load_skip_pairing_dataset(dataset_path)
        self.dataset_path = str(dataset_path)
        self.n = shared.n
        self.k = shared.k
        self.refined = shared.refined
        self.homogeneity = homogeneity

        self.partitions: list[Partition] = []
        self.families: list[FunctionalFamily] = []
        self._partition_to_index: dict[Partition, int] = {}
        input_rows: list[torch.Tensor] = []
        candidate_rows: list[torch.Tensor] = []

        for family in shared.families:
            indices: list[int] = []
            for partition in family.partitions:
                normalized = canonicalize_partition(partition)
                index = len(self.partitions)
                self.partitions.append(normalized)
                self._partition_to_index[normalized] = index
                indices.append(index)
                input_rows.append(partition_to_adjacency(normalized, self.n))
                candidate_rows.append(candidate_target_matrix(normalized, self.n))
            self.families.append(
                FunctionalFamily(
                    m=int(family.m),
                    skip=int(family.skip),
                    distribution=dict(sorted(family.distribution.items())),
                    indices=tuple(indices),
                )
            )

        self.inputs = torch.stack(input_rows)
        self.candidate_targets = torch.stack(candidate_rows)
        self.weak_targets: torch.Tensor | None = None

        self.validation_mask = self._build_validation_mask(validation_ratio, split_seed)
        self.validation_indices = [index for index, is_val in enumerate(self.validation_mask) if is_val]
        self.training_indices = [index for index, is_val in enumerate(self.validation_mask) if not is_val]

        self._family_order_by_m = sorted(range(len(self.families)), key=lambda idx: self.families[idx].m)
        self._partition_is_start: list[bool] = [False] * len(self.partitions)
        self._partition_prev: list[int | None] = [None] * len(self.partitions)
        self._homogeneity_ready = False
        self._homogeneity_preflight_done = False
        if homogeneity is not None:
            self._run_homogeneity_preflight(homogeneity)

    def _build_validation_mask(self, validation_ratio: float, split_seed: int) -> list[bool]:
        if not 0.0 <= validation_ratio < 1.0:
            raise ValueError("validation_ratio must be in [0, 1)")
        count = len(self.partitions)
        if validation_ratio == 0.0 or count < 2:
            return [False] * count
        validation_count = max(1, min(count - 1, int(round(count * validation_ratio))))
        rng = random.Random(split_seed)
        chosen = set(rng.sample(range(count), validation_count))
        return [index in chosen for index in range(count)]

    def current_targets(self) -> torch.Tensor:
        """Return the targets used for the next supervised update."""

        return self.weak_targets if self.weak_targets is not None else self.candidate_targets

    def _prepare_homogeneity(self) -> None:
        if self._homogeneity_ready:
            return

        for index, partition in enumerate(self.partitions):
            min_elem, _ = min_max_nonsingleton(partition)
            is_start = min_elem == 1
            self._partition_is_start[index] = is_start
            if not is_start:
                predecessor = shift_nonsingleton_blocks(partition, self.n, -1)
                if predecessor is None:
                    raise ValueError("Invalid homogeneity predecessor in dataset")
                prev_index = self._partition_to_index.get(predecessor)
                if prev_index is None:
                    raise ValueError("Missing homogeneity predecessor in dataset")
                self._partition_prev[index] = prev_index
        self._homogeneity_ready = True

    def _compute_homogeneity_domains(self, homogeneity: int) -> list[set[int]]:
        self._prepare_homogeneity()
        domains: list[set[int]] = [set() for _ in self.partitions]
        for family_index in self._family_order_by_m:
            family = self.families[family_index]
            support = {int(value) for value in family.distribution}
            for index in family.indices:
                if self._partition_is_start[index]:
                    domains[index] = set(support)
                else:
                    prev_index = self._partition_prev[index]
                    if prev_index is None:
                        raise ValueError("Missing predecessor during homogeneity preflight")
                    domains[index] = {
                        int(value) + int(homogeneity)
                        for value in domains[prev_index]
                        if int(value) + int(homogeneity) >= 0
                    }
        return domains

    def _family_feasible(self, family: FunctionalFamily, domains: list[set[int]]) -> bool:
        values = sorted(int(value) for value in family.distribution)
        value_to_node = {value: offset for offset, value in enumerate(values)}
        partition_count = len(family.indices)
        value_count = len(values)
        if partition_count != sum(int(count) for count in family.distribution.values()):
            return False

        source = 0
        sink = 1 + partition_count + value_count
        edges: list[tuple[int, int, int]] = []

        for local_index in range(partition_count):
            edges.append((source, 1 + local_index, 1))

        for local_index, partition_index in enumerate(family.indices):
            allowed = [value for value in domains[partition_index] if value in value_to_node]
            if not allowed:
                return False
            for value in allowed:
                node = 1 + partition_count + value_to_node[value]
                edges.append((1 + local_index, node, 1))

        for value, offset in value_to_node.items():
            capacity = int(family.distribution.get(value, 0))
            if capacity:
                edges.append((1 + partition_count + offset, sink, capacity))

        return _max_flow(sink + 1, edges) == partition_count

    def _run_homogeneity_preflight(self, homogeneity: int) -> None:
        if self._homogeneity_preflight_done:
            return
        domains = self._compute_homogeneity_domains(homogeneity)
        for family in self.families:
            if not self._family_feasible(family, domains):
                raise ValueError(
                    f"Homogeneity preflight failed for (m={family.m}, skip={family.skip}) "
                    f"with h={homogeneity}"
                )
        self._homogeneity_preflight_done = True

    def measure_value_assignments(self, assigned_values: list[int]) -> tuple[int, int]:
        """Return strict error counts for explicit integer assignments."""

        if len(assigned_values) != len(self.partitions):
            raise ValueError(
                f"Expected {len(self.partitions)} assignments, got {len(assigned_values)}"
            )
        strict_all = 0
        strict_validation = 0
        for family in self.families:
            predictions = [float(assigned_values[index]) for index in family.indices]
            _, errors = assign_family(predictions, family.distribution)
            strict_all += errors
            strict_validation += _count_validation_errors(
                predictions,
                family.distribution,
                family.indices,
                self.validation_mask,
            )
        return strict_all, strict_validation

    def _project_without_homogeneity(self, outputs: torch.Tensor) -> ProjectionResult:
        weak_targets = torch.zeros_like(outputs)
        assigned_values = [0] * len(self.partitions)
        strict_all = 0
        strict_validation = 0
        prediction_sums = outputs.sum(dim=(1, 2)).tolist()

        for family in self.families:
            predictions = [prediction_sums[index] for index in family.indices]
            assignments, errors = assign_family(predictions, family.distribution)
            strict_all += errors
            strict_validation += _count_validation_errors(
                predictions,
                family.distribution,
                family.indices,
                self.validation_mask,
            )
            for local_index, value in enumerate(assignments):
                partition_index = family.indices[local_index]
                weak_targets[partition_index] = top_k_matrix(outputs[partition_index], int(value))
                assigned_values[partition_index] = int(value)

        return ProjectionResult(
            weak_targets=weak_targets,
            assigned_values=assigned_values,
            strict_incorrect_all=strict_all,
            strict_incorrect_validation=strict_validation,
        )

    def _project_with_homogeneity(self, outputs: torch.Tensor, homogeneity: int) -> ProjectionResult:
        self._prepare_homogeneity()
        prediction_sums = outputs.sum(dim=(1, 2)).tolist()
        strict_all = 0
        strict_validation = 0
        for family in self.families:
            predictions = [prediction_sums[index] for index in family.indices]
            _, errors = assign_family(predictions, family.distribution)
            strict_all += errors
            strict_validation += _count_validation_errors(
                predictions,
                family.distribution,
                family.indices,
                self.validation_mask,
            )

        assigned_values: list[int | None] = [None] * len(self.partitions)
        for family_index in self._family_order_by_m:
            family = self.families[family_index]
            start_indices = [index for index in family.indices if self._partition_is_start[index]]
            non_start_indices = [index for index in family.indices if not self._partition_is_start[index]]

            forced_distribution: dict[int, int] = {}
            for index in non_start_indices:
                prev_index = self._partition_prev[index]
                if prev_index is None or assigned_values[prev_index] is None:
                    raise ValueError("Missing predecessor assignment during homogeneity projection")
                value = int(assigned_values[prev_index]) + int(homogeneity)
                if value < 0:
                    raise ValueError(f"Homogeneity shift produced negative value {value}")
                assigned_values[index] = value
                forced_distribution[value] = forced_distribution.get(value, 0) + 1

            residual_distribution = _subtract_distribution(family.distribution, forced_distribution)
            if sum(residual_distribution.values()) != len(start_indices):
                raise ValueError(
                    f"Homogeneity counts do not match for (m={family.m}, skip={family.skip})"
                )

            if start_indices:
                start_predictions = [prediction_sums[index] for index in start_indices]
                assignments, _ = assign_family(start_predictions, residual_distribution)
                for index, value in zip(start_indices, assignments):
                    assigned_values[index] = int(value)

        if any(value is None for value in assigned_values):
            raise ValueError("Homogeneity projection failed to assign all partitions")

        concrete_values = [int(value) for value in assigned_values]
        weak_targets = torch.zeros_like(outputs)
        for index, value in enumerate(concrete_values):
            weak_targets[index] = top_k_matrix(outputs[index], value)

        return ProjectionResult(
            weak_targets=weak_targets,
            assigned_values=concrete_values,
            strict_incorrect_all=strict_all,
            strict_incorrect_validation=strict_validation,
        )

    def project(self, outputs: torch.Tensor) -> ProjectionResult:
        """Project the current model outputs onto the rigid family constraints."""

        if outputs.shape != self.inputs.shape:
            raise ValueError(
                f"Expected outputs with shape {tuple(self.inputs.shape)}, got {tuple(outputs.shape)}"
            )
        if self.homogeneity is None:
            result = self._project_without_homogeneity(outputs)
        else:
            result = self._project_with_homogeneity(outputs, self.homogeneity)
        self.weak_targets = result.weak_targets
        return result

    def assignments_payload(
        self,
        assigned_values: list[int],
        *,
        metadata: dict[str, object] | None = None,
    ) -> dict[str, object]:
        """Serialize integer assignments in the public JSON structure."""

        if len(assigned_values) != len(self.partitions):
            raise ValueError(
                f"Expected {len(self.partitions)} assignments, got {len(assigned_values)}"
            )
        families_payload: list[dict[str, object]] = []
        for family in self.families:
            entries = []
            for index in family.indices:
                entries.append(
                    {
                        "partition": [list(block) for block in self.partitions[index]],
                        "value": int(assigned_values[index]),
                    }
                )
            families_payload.append(
                {
                    "m": int(family.m),
                    "skip": int(family.skip),
                    "distribution": {str(key): int(value) for key, value in family.distribution.items()},
                    "entries": entries,
                }
            )

        payload: dict[str, object] = {
            "metadata": {
                "dataset_path": str(self.dataset_path),
                "n": int(self.n),
                "k": int(self.k),
                "refined": bool(self.refined),
                "num_partitions": len(self.partitions),
                "num_families": len(self.families),
            },
            "families": families_payload,
        }
        if metadata:
            payload["metadata"].update(metadata)
        return payload

    def write_assignments(
        self,
        path: str | Path,
        assigned_values: list[int],
        *,
        metadata: dict[str, object] | None = None,
    ) -> None:
        """Write explicit assignments to JSON."""

        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = self.assignments_payload(assigned_values, metadata=metadata)
        path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


def load_functional_dataset(
    dataset_path: str | Path,
    *,
    validation_ratio: float = 0.01,
    split_seed: int = 42,
    homogeneity: int | None = None,
) -> FunctionalDataset:
    """Load the canonical functional dataset view."""

    return FunctionalDataset(
        dataset_path,
        validation_ratio=validation_ratio,
        split_seed=split_seed,
        homogeneity=homogeneity,
    )


def evaluate_named_statistic(
    dataset_path: str | Path,
    name: str,
    *,
    validation_ratio: float = 0.01,
    split_seed: int = 42,
) -> dict[str, object]:
    """Evaluate one of the named functional statistics."""

    if name not in NAMED_STATISTICS:
        available = ", ".join(sorted(NAMED_STATISTICS))
        raise ValueError(f"Unknown statistic {name!r}. Available: {available}")

    dataset = load_functional_dataset(
        dataset_path,
        validation_ratio=validation_ratio,
        split_seed=split_seed,
    )
    values = [int(NAMED_STATISTICS[name](partition)) for partition in dataset.partitions]
    strict_all, strict_validation = dataset.measure_value_assignments(values)
    return {
        "name": name,
        "strict_incorrect_all": strict_all,
        "strict_incorrect_validation": strict_validation,
        "assignments": values,
    }
