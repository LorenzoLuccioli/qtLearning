"""Public MapSeek-Symbolic package.

The package exposes the small set of functions that are most useful when the
repository is used as a library rather than only through the command line.
"""

from __future__ import annotations

from importlib import import_module

_EXPORTS = {
    "FlattenedDataset": ".parallel_evaluator",
    "GeneratorConfig": ".generate_logical_formulas",
    "IterativeConfig": ".iterative",
    "ModelConfig": ".model",
    "Transformer": ".model",
    "create_datasets": ".model",
    "evaluate_formula": ".parallel_evaluator",
    "evaluate_formulas": ".parallel_evaluator",
    "generate_formulas": ".generate_logical_formulas",
    "load_dataset": ".parallel_evaluator",
    "resolve_device": ".model",
    "run_search": ".iterative",
    "train_model": ".model",
}

__all__ = [
    "__version__",
    "FlattenedDataset",
    "GeneratorConfig",
    "IterativeConfig",
    "ModelConfig",
    "Transformer",
    "create_datasets",
    "evaluate_formula",
    "evaluate_formulas",
    "generate_formulas",
    "load_dataset",
    "resolve_device",
    "run_search",
    "train_model",
]

__version__ = "0.1.0"


def __getattr__(name: str) -> object:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module = import_module(_EXPORTS[name], __name__)
    return getattr(module, name)


def __dir__() -> list[str]:
    return sorted(list(globals()) + list(__all__))
