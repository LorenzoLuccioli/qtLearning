# Paper Statistics

The repository contains both search pipelines from the paper. The functional pipeline is capable of rediscovering the following closed-form statistics on the same refined `k=3` skip-pairing benchmark.

## Leap

For `ab | cd`:

```text
leap(ab | cd) = c - 2 + max(0, c - b)
```

For `abd`:

```text
leap(abd) = b - 2
```

## Mag

For `ab | cd`:

```text
mag(ab | cd) = a + max(b, c) - 2 - ceil((b - a) / 2)
```

For `abd`:

```text
mag(abd) = a + b - 2 - ceil((b - a) / 2)
```

## Skew

For `ab | cd`:

```text
skew(ab | cd) = c - 2 + a   if b < c
skew(ab | cd) = c - 2       otherwise
```

For `abd`:

```text
skew(abd) = b - 2
```

These formulas are included here as reference material. The functions `mag`, `leap`, and `skew` are implemented in `mapseek/common/noncrossing.py`; they are not hardcoded into the methods.
