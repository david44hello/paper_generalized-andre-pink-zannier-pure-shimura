# From graph height to a determinant bound

## 1. The compared theorem

[Proposition 2.6(3), equation (2.11), pages 11–12](https://doi.org/10.5281/zenodo.25076928)
corresponds to `APZ.Isogeny.exists_primitive_isogeny_of_graph_span`.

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

The first three coordinates are the input and the last three are the output.
The hypothesis `hspan` is an equivalence. Membership of each generator in the graph
alone would allow the zero set for any g. The paper assumes ω ≥ 1. Here this follows
because a spanning set for the full graph must contain a nonzero integral vector.

## 2. How the bound follows

In [APZ/Isogeny.lean](APZ/Isogeny.lean), `exists_primitive_representative` clears
denominators and divides out the common factor. In the displayed coordinates,
`phi_conjugation` gives the matrix of the action. Its denominator before reduction
is det M. Its numerator contains the four squared entries of M up to signs, with
greatest common divisor one. Thus every integer clearing the action's denominators
is divisible by det M (`denominator_iff_det_dvd`).

Project the generators to their input triples and choose three independent projections.
Their determinant is nonzero. Multiplication by the adjugate shows that its absolute
value clears all denominators of the action (`denominator_of_graph_span`). Each
projected column has length at most √3 ω, so the determinant has absolute value at
most (√3 ω)³. Divisibility gives the asserted bound. The proof uses Mathlib for
matrix operations, rational spans and arithmetic.

## 3. Limits and other proofs

The comparison covers only the matrix assertion of Proposition 2.6(3), equation
(2.11). It assumes the graph description. The geometric interpretation as an
isogeny, the global André–Pink–Zannier conjecture and uniformity results are outside
this comparison. The library keeps the other 46 results. The four external inputs
and their conditional consequences remain separate.

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT_NOTES.md](AUDIT_NOTES.md) describe the
Lie lattices, frames, descent, complexity transfers and field-degree calculations.
The four unrefereed Appendix A inputs are propositions in
[APZ/UNREFEREED/Inputs.lean](APZ/UNREFEREED/Inputs.lean). The bounded-lift and
Ackermann counting deductions take the relevant inputs as arguments. Neither
comparison module imports those files. The global Theorems 1.1 and 1.2, Corollary
1.3, Lemmas 3.4 and 3.6 and the fundamental-discriminant step in Proposition 2.6(2)
remain outside the proofs.

## 4. Verification

[Run the two commands](README.md#how-to-verify) to build and compare this statement.
The challenge imports only Mathlib. It contains one deliberate proof placeholder.
There are no placeholders or custom axioms in the proof modules.

The following evidence concerns the unchanged proof library. A clean build with
Lean 4.35.0 succeeded with zero errors. All 218 named axiom reports used only the
three standard axioms. Lean replayed all 24 APZ modules, including the three
conditional modules. The export covered 545 safe constants and omitted one unsafe
or partial declaration. It contained 52,789 declaration records with SHA-256
`15121293f1633434c0c70114bf0c4fbf5b7799821fed87166a709b4fca3e88a5`.

All seven checker runs passed. Lean ran in default and paranoid modes
(`leanchecker --from-export` and `leanchecker-paranoid --from-export`).
`lean4lean --import` counted 52,786 declarations. `con-leche --verified` and
`con-ron --verified` each counted 52,789. Bundled NanoDa and standalone NanoDa
0.4.32 each counted 54,903 with no typechecking errors. Both reported a separate
diagnostic when printing axioms. They are two runs of one implementation.
These counts follow each tool's convention. The export checks concern the library.
Use the comparator command above to check the selected statement.
