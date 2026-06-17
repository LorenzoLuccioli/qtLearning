"""Combinatorial helpers"""

from __future__ import annotations

from itertools import combinations
from typing import Iterable, Sequence


Block = tuple[int, ...]
Partition = tuple[Block, ...]


def canonicalize_partition(partition: Sequence[Iterable[int]]) -> Partition:
    """Return a sorted, hashable partition representation."""

    blocks = [tuple(sorted(int(x) for x in block)) for block in partition]
    blocks.sort(key=lambda block: (block[0], len(block), block))
    return tuple(blocks)


def partition_from_blocks(n: int, blocks: Iterable[Iterable[int]]) -> Partition:
    """Build a full partition from its non-singleton blocks."""

    return with_singletons(n, [tuple(sorted(int(x) for x in block)) for block in blocks])


def non_singleton_blocks(partition: Sequence[Sequence[int]]) -> list[Block]:
    return [tuple(block) for block in canonicalize_partition(partition) if len(block) > 1]


def skip_statistic(partition: Sequence[Sequence[int]]) -> int:
    """Return the skip statistic from the paper."""

    return sum(block[-1] - block[0] - len(block) + 1 for block in canonicalize_partition(partition))


def largest_nonsingleton_element(partition: Sequence[Sequence[int]]) -> int:
    """Return the largest element lying in a non-singleton block."""

    blocks = non_singleton_blocks(partition)
    if not blocks:
        raise ValueError("Expected at least one non-singleton block")
    return max(block[-1] for block in blocks)


def min_max_nonsingleton(partition: Sequence[Sequence[int]]) -> tuple[int, int]:
    """Return the minimum and maximum elements from non-singleton blocks."""

    blocks = non_singleton_blocks(partition)
    if not blocks:
        raise ValueError("Expected at least one non-singleton block")
    return min(block[0] for block in blocks), max(block[-1] for block in blocks)


def shift_nonsingleton_blocks(partition: Sequence[Sequence[int]], n: int, delta: int) -> Partition | None:
    """Shift all non-singleton blocks by ``delta`` and rebuild singleton blocks."""

    shifted: list[Block] = []
    for block in non_singleton_blocks(partition):
        new_block = tuple(x + delta for x in block)
        if new_block[0] < 1 or new_block[-1] > n:
            return None
        shifted.append(new_block)

    active = {x for block in shifted for x in block}
    if len(active) != sum(len(block) for block in shifted):
        return None

    singletons = [(i,) for i in range(1, n + 1) if i not in active]
    return canonicalize_partition(list(shifted) + singletons)


def blocks_cross(block1: Block, block2: Block) -> bool:
    """Return whether two blocks cross in the noncrossing sense."""

    for i in range(len(block1)):
        for k in range(i + 1, len(block1)):
            a = block1[i]
            c = block1[k]
            for j in range(len(block2)):
                for l in range(j + 1, len(block2)):
                    b = block2[j]
                    d = block2[l]
                    if a < b < c < d or b < a < d < c:
                        return True
    return False


def is_noncrossing(blocks: Sequence[Block]) -> bool:
    for i in range(len(blocks)):
        for j in range(i + 1, len(blocks)):
            if blocks_cross(blocks[i], blocks[j]):
                return False
    return True


def with_singletons(n: int, blocks: Sequence[Block]) -> Partition:
    """Add singleton blocks and return a full partition."""

    active = {x for block in blocks for x in block}
    full_blocks = list(blocks) + [(i,) for i in range(1, n + 1) if i not in active]
    return canonicalize_partition(full_blocks)


def integer_partitions(total: int, max_part: int | None = None) -> Iterable[list[int]]:
    """Yield the integer partitions of ``total`` in reverse lexicographic order."""

    if max_part is None:
        max_part = total
    if total == 0:
        yield []
        return

    for part in range(min(max_part, total), 0, -1):
        for rest in integer_partitions(total - part, part):
            yield [part] + rest


def block_choices(elements: Sequence[int], sizes: Sequence[int]) -> Iterable[list[Block]]:
    """Yield block decompositions of ``elements`` with the requested sizes.

    When repeated sizes occur we force the leftmost block to contain the smallest
    available element, which removes duplicate decompositions coming from
    permuting equal-sized blocks.
    """

    if not sizes:
        yield []
        return

    size = sizes[0]
    require_smallest = size in sizes[1:]
    for combo in combinations(elements, size):
        if require_smallest and combo[0] != elements[0]:
            continue
        chosen = set(combo)
        remaining = [value for value in elements if value not in chosen]
        for rest in block_choices(remaining, sizes[1:]):
            yield [tuple(combo)] + rest


def iter_k3_noncrossing_partitions(n: int) -> Iterable[Partition]:
    """Iterate the noncrossing partitions used in the `k=3` benchmark."""

    for a, b, c in combinations(range(1, n + 1), 3):
        yield with_singletons(n, [(a, b, c)])

    for a, b, c, d in combinations(range(1, n + 1), 4):
        yield with_singletons(n, [(a, b), (c, d)])
        yield with_singletons(n, [(a, d), (b, c)])


def iter_noncrossing_partitions(n: int, k: int) -> Iterable[Partition]:
    """Iterate the partitions used by the skip-pairing datasets.

    These are the noncrossing partitions of ``[1..n]`` with ``n-k+1`` blocks.
    """

    if k < 1 or n < k:
        raise ValueError("Expected n >= k >= 1")
    if k == 1:
        yield tuple((i,) for i in range(1, n + 1))
        return
    if k == 3:
        yield from iter_k3_noncrossing_partitions(n)
        return

    for part_sizes in integer_partitions(k - 1):
        block_sizes = [size + 1 for size in part_sizes]
        subset_size = sum(block_sizes)
        for subset in combinations(range(1, n + 1), subset_size):
            elements = list(subset)
            for blocks in block_choices(elements, block_sizes):
                if is_noncrossing(blocks):
                    yield partition_from_blocks(n, blocks)


def partition_to_symbolic_quadruple(partition: Sequence[Sequence[int]]) -> list[int]:
    """Convert a partition into the symbolic pipeline's `(a,b,c,d)` encoding."""

    blocks = non_singleton_blocks(partition)
    block_sizes = sorted(len(block) for block in blocks)

    if block_sizes == [3]:
        a, b, d = list(blocks[0])
        return [int(a), int(b), int(b), int(d)]

    if block_sizes == [2, 2]:
        values = sorted({x for block in blocks for x in block})
        if len(values) != 4:
            raise ValueError("Expected four distinct values in the 2+2 case")
        return [int(value) for value in values]

    raise ValueError(f"Unsupported block pattern for the k=3 benchmark: {block_sizes}")


def candidate_value(partition: Sequence[Sequence[int]]) -> int:
    """Return the warm-start candidate value used in the functional pipeline."""

    blocks = non_singleton_blocks(partition)
    nonlargest = sorted(
        value
        for block in blocks
        for value in block
        if value != block[-1]
    )
    return sum(value - index for index, value in enumerate(nonlargest, start=1))


def mag_statistic(partition: Sequence[Sequence[int]]) -> int:
    """Return the ``mag`` statistic reported in the paper."""

    blocks = non_singleton_blocks(partition)
    block_sizes = sorted(len(block) for block in blocks)

    if block_sizes == [2, 2]:
        (a, b), (c, d) = sorted((tuple(block) for block in blocks))
        if b < c:
            return a + c - 2 - (b - a + 1) // 2
        return a + c - 2 - (c - a + 1) // 2

    if block_sizes == [3]:
        a, b, c = blocks[0]
        return a + b - 2 - (b - a + 1) // 2

    raise ValueError(f"Unsupported block pattern for mag: {block_sizes}")


def leap_statistic(partition: Sequence[Sequence[int]]) -> int:
    """Return the ``leap`` statistic reported in the paper."""

    blocks = non_singleton_blocks(partition)
    block_sizes = sorted(len(block) for block in blocks)

    if block_sizes == [2, 2]:
        (a, b), (c, d) = sorted((tuple(block) for block in blocks))
        if b < c:
            return 2 * c - b - 2
        return c - 2

    if block_sizes == [3]:
        a, b, c = blocks[0]
        return b - 2

    raise ValueError(f"Unsupported block pattern for leap: {block_sizes}")


def skew_statistic(partition: Sequence[Sequence[int]]) -> int:
    """Return the ``skew`` statistic reported in the paper."""

    blocks = non_singleton_blocks(partition)
    block_sizes = sorted(len(block) for block in blocks)

    if block_sizes == [2, 2]:
        (a, b), (c, d) = sorted((tuple(block) for block in blocks))
        if b < c:
            return a + c - 2
        return c - 2

    if block_sizes == [3]:
        a, b, c = blocks[0]
        return b - 2

    raise ValueError(f"Unsupported block pattern for skew: {block_sizes}")
