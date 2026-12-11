# A determinant bound for primitive integral representatives of conjugation on trace-zero matrices

Let g be a rational 2 × 2 matrix with positive determinant. Write (x, y, z) for the
trace-zero matrix with rows (x, y) and (z, −x). Suppose a set of integer six-vectors
spans the **whole graph** of conjugation by g over Q in these coordinates. Assume
each coordinate of each generator has absolute value at most ω. Then g = tM for a
nonzero rational t and an integer matrix M whose four entries have greatest common
divisor one. The matrix M induces the same action and satisfies

**0 < det M ≤ 3√3 ω³ < 6ω³.**

The comparison covers only the matrix assertion of Proposition 2.6(3), equation
(2.11). It assumes the graph description. The geometric interpretation as an
isogeny, the global André–Pink–Zannier conjecture and uniformity results are outside
this comparison. The library keeps the other 46 results. The four external inputs
and their conditional consequences remain separate.

The [proof guide](WHAT_TO_READ.md) explains the denominator argument in
[Isogeny.lean](APZ/Isogeny.lean). The [claim map](CLAIM_MAP.tsv) lists all 47 results.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/) and run the following
commands in `lean/` using the pinned Lean and Mathlib 4.35.0 dependencies.

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

The first command checks the frozen hashes, builds the proof and companion modules,
and verifies 218 axiom reports, including the one comparison target. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The second checks
`APZ.Isogeny.exists_primitive_isogeny_of_graph_span` against the statement
in `RegistryChallenge.lean`. That file contains the sole deliberate `sorry`.
On success the comparator prints `Your solution is okay!`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
