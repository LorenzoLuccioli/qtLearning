"""Shared data and utility layer for MapSeek."""

from .datasets import (
    SkipPairingDataset,
    SkipPairingFamily,
    build_skip_pairing_dataset_payload,
    load_qt_narayana,
    load_skip_pairing_dataset,
)
from .formats import (
    read_evaluation_results,
    read_formula_file,
    write_evaluation_results,
    write_formula_file,
)
from .noncrossing import (
    Partition,
    candidate_value,
    canonicalize_partition,
    leap_statistic,
    mag_statistic,
    partition_to_symbolic_quadruple,
    skew_statistic,
    skip_statistic,
)
from .paths import (
    dataset_filename,
    dataset_path,
    default_dataset_path,
    default_qt_path,
    ensure_dir,
    package_data_dir,
    project_root,
    qt_filename,
    qt_path,
)

__all__ = [
    "SkipPairingDataset",
    "SkipPairingFamily",
    "Partition",
    "build_skip_pairing_dataset_payload",
    "candidate_value",
    "canonicalize_partition",
    "dataset_filename",
    "dataset_path",
    "default_dataset_path",
    "default_qt_path",
    "ensure_dir",
    "leap_statistic",
    "load_qt_narayana",
    "load_skip_pairing_dataset",
    "mag_statistic",
    "package_data_dir",
    "partition_to_symbolic_quadruple",
    "project_root",
    "qt_filename",
    "qt_path",
    "read_evaluation_results",
    "read_formula_file",
    "skew_statistic",
    "skip_statistic",
    "write_evaluation_results",
    "write_formula_file",
]
