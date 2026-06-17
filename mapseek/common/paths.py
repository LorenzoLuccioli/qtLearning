"""Path helpers."""

from __future__ import annotations

from pathlib import Path


def project_root() -> Path:
    return Path(__file__).resolve().parents[2]


def package_data_dir() -> Path:
    return Path(__file__).resolve().parents[1] / "data"


def qt_filename(n_max: int, k: int) -> str:
    return f"qt_narayana_n{int(n_max)}_k{int(k)}.json"


def dataset_filename(n: int, k: int, *, refined: bool = True) -> str:
    suffix = "_refined" if refined else ""
    return f"skip_pairing_n{int(n)}_k{int(k)}{suffix}.json"


def qt_path(n_max: int, k: int) -> Path:
    return package_data_dir() / qt_filename(n_max, k)


def dataset_path(n: int, k: int, *, refined: bool = True) -> Path:
    return package_data_dir() / dataset_filename(n, k, refined=refined)


def default_dataset_path() -> Path:
    return dataset_path(14, 3, refined=True)


def default_qt_path() -> Path:
    return qt_path(14, 3)


def ensure_dir(path: str | Path) -> Path:
    """Create ``path`` if needed and return it as a ``Path``."""

    path = Path(path)
    path.mkdir(parents=True, exist_ok=True)
    return path
