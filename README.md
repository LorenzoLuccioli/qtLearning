# Mapping Uncharted Symmetries

Code and Lean formalization release for **Mapping Uncharted Symmetries:
Machine Discovery in Combinatorics**.

Eugenio Cainelli, Lorenzo Luccioli, Alessandro Iraci, Michele D'Adderio,
Giovanni Paolini

[[Paper](https://arxiv.org/abs/2605.19063)] [[License](LICENSE)]

This repository contains the two computational pipelines introduced in the
paper, together with a Lean 4 formalization of q,t-Narayana and
noncrossing partition results around the benchmark.

![Atlas of notable statistics for k = 3](docs/assets/statistics-atlas.png)

## Contents

- `mapseek/`: the MapSeek Python package.
  - `mapseek.functional`: pseudo-labeling based search.
  - `mapseek.symbolic`: symbolic search over formulas.
  - `mapseek.common`: shared noncrossing-partition utilities, dataset builders,
    and file formats.
- `mapseek/data/`: benchmark data used by both MapSeek pipelines.
- `Formalization/`: Lean 4 formalization of q,t-Narayana combinatorics,
  noncrossing partitions, and polyomino statistics.
- `examples/`: small reference outputs and paper-statistics notes.
- `tests/`: Python smoke tests for the MapSeek package.

## Skip-pairing Benchmark

The main benchmark is the refined skip-pairing benchmark for noncrossing
partitions with `n = 14` and `k = 3`.

The main files are:

- `mapseek/data/skip_pairing_n14_k3_refined.json`
- `mapseek/data/qt_narayana_n14_k3.json`

The shared dataset builders can also regenerate other `n,k` instances.

## Installing MapSeek

The Python code supports Python `3.11` through `3.14`. We recommend using
[`uv`](https://docs.astral.sh/uv/) to create the environment and install the
package.

```bash
uv sync --extra train --frozen
```

## MapSeek Quick Start

Run the functional search pipeline:

```bash
uv run --extra train --frozen python -m mapseek.functional.search \
  --work-dir /tmp/mapseek-functional \
  --device cpu
```

Run the functional smoke test:

```bash
uv run --extra train --frozen python -m mapseek.functional.smoke --device cpu
```

Generate an initial pool of symbolic formulas:

```bash
uv run --extra train --frozen python -m mapseek.symbolic.generate_logical_formulas \
  --output /tmp/formulas.jsonl \
  --num-formulas 100000
```

Evaluate formulas on the refined benchmark:

```bash
uv run --extra train --frozen python -m mapseek.symbolic.parallel_evaluator \
  --formulas /tmp/formulas.jsonl \
  --output /tmp/distances.jsonl
```

Run the end-to-end deep-CEM search loop:

```bash
uv run --extra train --frozen python -m mapseek.symbolic.iterative \
  --initial-formulas /tmp/formulas.jsonl \
  --work-dir /tmp/mapseek-symbolic \
  --device cpu
```

Run the symbolic smoke test:

```bash
uv run --extra train --frozen python -m mapseek.symbolic.smoke --device cpu
```

## Reproducing the Paper Experiments

The repository defaults are aligned with the paper setting on the refined
`N_{14,3}` benchmark.

For the functional pipeline, the main experiment regimes from the paper are:

```bash
# initial setting
uv run --extra train --frozen python -m mapseek.functional.search \
  --work-dir /tmp/mapseek-functional \
  --device cpu \
  --validation-ratio 0.01 \
  --max-iterations 1000

# warm start
uv run --extra train --frozen python -m mapseek.functional.search \
  --work-dir /tmp/mapseek-functional \
  --device cpu \
  --warm-start-epochs 20 \
  --validation-ratio 0.10 \
  --max-iterations 300

# homogeneity-constrained runs
uv run --extra train --frozen python -m mapseek.functional.search \
  --work-dir /tmp/mapseek-functional \
  --device cpu \
  --homogeneity 1 \
  --validation-ratio 0.05 \
  --max-iterations 1000
```

For the symbolic pipeline, the public code exposes the same deep-CEM style
search loop used in the paper, together with the formula generator and
evaluator used to build each round. A paper-scale symbolic run can be launched
with:

```bash
uv run --extra train --frozen python -m mapseek.symbolic.generate_logical_formulas \
  --output /tmp/formulas.jsonl \
  --num-formulas 1000000

uv run --extra train --frozen python -m mapseek.symbolic.iterative \
  --initial-formulas /tmp/formulas.jsonl \
  --work-dir /tmp/mapseek-symbolic \
  --device cpu
```

The paper reports results across 20 different initial generator configurations
varying recursion depth, operator probabilities, and formula length. The public
generator exposes these controls directly.

## Data Regeneration

To regenerate the bundled `q,t`-Narayana reference data:

```bash
uv run --extra train --frozen python -m mapseek.common.build_qt_narayana \
  --n-max 14 \
  --k 3 \
  --output /tmp/qt_narayana_n14_k3.json
```

To rebuild the refined skip-pairing dataset from a `q,t` file:

```bash
uv run --extra train --frozen python -m mapseek.common.build_skip_pairing_dataset \
  --n 14 \
  --k 3 \
  --qt /tmp/qt_narayana_n14_k3.json \
  --output /tmp/skip_pairing_n14_k3_refined.json
```

The same commands work for other `n,k` choices by changing `--n-max`, `--n`,
and `--k`.

## Lean Formalization

The Lean code uses Lean 4 with mathlib `v4.28.0`.

```bash
lake exe cache get
lake build Formalization
```

The reader-facing Lean entry point is `Formalization.lean`. It imports the
curated formalization bundle and lists the main public declarations with
`#check`s.

![Overview of the Lean formalization modules](docs/assets/formalization-graph.png)

The formalization includes:

- general noncrossing partitions `NC n k`;
- a specialized `k = 3` noncrossing partition model `NC3 n`;
- rectangular polyominoes `Polyomino m n`;
- three-column polyominoes `Poly3 n`;
- q,t-polynomial and Narayana-pair infrastructure.

Highlighted declarations include:

- `Polyomino.area_bounce_pair`: area and bounce form a Narayana pair for
  polyominoes.
- `Poly_NC_equiv`: the equivalence between polyominoes and noncrossing
  partitions.
- `NC.EquallyDistributed_area_skip`: area and skip are equidistributed on
  noncrossing partitions.
- `NC.skip_mingarc_pair`: skip and mingarc form a Narayana pair.
- `NC3.area_bounce_pair`, `NC3.area_leap_pair`, `NC3.area_skew_pair`,
  `NC3.area_mag_pair`, `NC3.skip_leap_pair`, `NC3.skip_skew_pair`,
  `NC3.skip_skewFlip_pair`, and `NC3.skip_mag_pair`: Narayana-pair results in
  the `k = 3` model.
- `Narayana.qtPoly_3_symm`: symmetry of the q,t-Narayana polynomial for
  `m = 3`.

Useful focused checks:

```bash
lake build Formalization
lake build Formalization.Noncrossing.SkipMingarc
lake build Formalization.qt.Symmetric
```

## Contact

This is a research-code release rather than an actively maintained software
project. If you are interested in extending it, reusing it, or reporting a
problem, please contact the paper authors.

## Citation

If you use this repository in your work, please cite the paper:

```bibtex
@article{cainelli2026mapping,
  title={Mapping Uncharted Symmetries: Machine Discovery in Combinatorics},
  author={Cainelli, Eugenio and Luccioli, Lorenzo and Iraci, Alessandro and D'Adderio, Michele and Paolini, Giovanni},
  journal={arXiv preprint arXiv:2605.19063},
  year={2026}
}
```

## License

This repository is released under the Apache License 2.0. See `LICENSE`.
