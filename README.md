# A determinant bound for primitive integral representatives of conjugation on trace-zero matrices

Let g be a rational 2 × 2 matrix with positive determinant. Write (x, y, z) for the
trace-zero matrix with rows (x, y) and (z, −x). Suppose a set of integer six-vectors
spans the **whole graph** of conjugation by g over Q in these coordinates. Assume
each coordinate of each generator has absolute value at most ω. Then g = tM for a
nonzero rational t and an integer matrix M whose four entries have greatest common
divisor one. The matrix M induces the same action and satisfies

**0 < det M ≤ 3√3 ω³ < 6ω³.**

Multiplying g by a nonzero rational scalar preserves its action and can make
its determinant arbitrarily large. Removing the scalar gives an integral matrix
with coprime entries. The theorem bounds the determinant of that representative.

## What is in this repository

The comparison covers only the matrix assertion of Proposition 2.6(3), equation
(2.11). It assumes the graph description. The geometric interpretation as an
isogeny, the global André–Pink–Zannier conjecture and uniformity results are outside
this comparison. The library keeps the other 46 results. The four external inputs
and their conditional consequences remain separate.

[The Lean project](lean/) contains the proof, the single statement for comparison,
and [instructions for checking it](lean/README.md). The [proof guide](lean/WHAT_TO_READ.md)
explains the argument and the checks on the wider library. The
[preflight workflow](.github/workflows/palomar-preflight.yml) specifies the build environment.

Dave Goel, [*Effective and Uniform Generalized André–Pink–Zannier in All Pure Shimura
Varieties*, version 1.06](https://doi.org/10.5281/zenodo.25076928).
[All versions](https://doi.org/10.5281/zenodo.25076927) · [Hexagon](https://hexagonmath.org/2612.01192)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
See [LICENSE](LICENSE) and [NOTICE](NOTICE).
