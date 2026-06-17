"""Public MapSeek-Functional package."""

from __future__ import annotations

from importlib import import_module

_EXPORTS = {
    "FunctionalDataset": ".data",
    "FunctionalFamily": ".data",
    "FunctionalModelConfig": ".model",
    "FunctionalSearchConfig": ".search",
    "FunctionalTransformer": ".model",
    "ProjectionResult": ".data",
    "evaluate_named_statistic": ".data",
    "load_functional_dataset": ".data",
    "predict_score_matrices": ".model",
    "resolve_device": ".model",
    "run_search": ".search",
    "train_one_epoch": ".model",
}

__all__ = [
    "FunctionalDataset",
    "FunctionalFamily",
    "FunctionalModelConfig",
    "FunctionalSearchConfig",
    "FunctionalTransformer",
    "ProjectionResult",
    "evaluate_named_statistic",
    "load_functional_dataset",
    "predict_score_matrices",
    "resolve_device",
    "run_search",
    "train_one_epoch",
]


def __getattr__(name: str) -> object:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module = import_module(_EXPORTS[name], __name__)
    return getattr(module, name)


def __dir__() -> list[str]:
    return sorted(list(globals()) + list(__all__))
