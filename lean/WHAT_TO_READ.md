# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements correspond to the frozen `v1.06`
manuscript (*Effective and Uniform Generalized André–Pink–Zannier in All Pure Shimura Varieties*,
Dave Goel, December 10, 2026, 27 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `47` declarations in `comparator.json` are **100% unconditional**, checked with exact
definition matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Factored Lie-lattice & direct-sum bracket laws (7):** `APZ.PureShimura.{coordinate_add_lie,
  coordinate_lie_add, coordinate_lie_self, coordinate_leibniz, realSpan_bracket_closed}` and
  `APZ.ProductIndex.{directSum_alt, directSum_jac}` (`APZ/LieBridge.lean`, `APZ/ProductIndex.lean`).
- **Proposition 2.2(1)–(2) (2):** `APZ.PureShimura.cartan_structure` and
  `APZ.PureShimura.cartan_reductivity` (`APZ/Cartan.lean`).
- **Proposition 2.3(1)–(2), eq. `(2.8)`, & Lemma 3.3(1) (10):**
  `APZ.ProductIndex.{complexDimension_directSum, hermitianDomain_directSum_iff, index_level_three,
  product_level_three, index_directSum, congruence_off_diagonal_zero, square_small,
  square_level_three}` and `APZ.SimpleAtoms.{productIndex_factorial, square_level_three_index}`
  (`APZ/ProductIndex.lean`, `APZ/SimpleAtoms.lean`).
- **Proposition 2.4(1) (4):** `APZ.adjoint_rank_on_domain`,
  `APZ.PureShimura.exists_frame_of_mem_hermitianDomain`,
  `APZ.PureShimura.IsForm.petersson_descends`, and
  `APZ.PureShimura.IsForm.existsUnique_bounded_petersson` (`APZ/DomainRank.lean`,
  `APZ/Eigenframes.lean`, `APZ/Frames.lean`).
- **Proposition 2.5(1)–(2) & eq. `(2.9)` (5):**
  `APZ.PureShimura.closed_iff_invariant_and_subgroupClosed`,
  `APZ.PureShimura.IsForm.exists_descended_separator`, `APZ.special_lift_iff`,
  `APZ.complexity_lift_iff`, and `APZ.special_complexity_minimum` (`APZ/Descent.lean`,
  `APZ/FormDescent.lean`, `APZ/Minimum.lean`).
- **Proposition 2.6(1)–(4) & eqs. `(2.10)`–`(2.12)` (8):** `APZ.cramer_basis_transfer`,
  `APZ.graph_basis_height`, `APZ.Hecke.hecke_graph_index_bound`, `APZ.cm_discriminant_transfer`,
  `APZ.Isogeny.exists_primitive_isogeny_of_graph_span`, `APZ.bounded_kernel_generators`,
  `APZ.orthogonal_fixed_discriminant`, and `APZ.complexityAtMost_orthogonal_transfer`
  (`APZ/Hadamard.lean`, `APZ/Hecke.lean`, `APZ/CMPoint.lean`, `APZ/Isogeny.lean`,
  `APZ/Lattice.lean`).
- **Proposition 2.7(1)–(2) eq. `(2.13)` & Lemma 3.5(1)–(2) (6):**
  `APZ.Degrees.{finite_extension, adjoin_root, compositum_number_field, compositum_of_trdeg_add,
  coordinate_field_relative_degree}` and `APZ.Segre.fiber_equations` (`APZ/Degrees.lean`,
  `APZ/Segre.lean`).
- **Sections 3.1 & 4 & Non-Vacuity (5):** `APZ.MumfordTate.{mtLie_le_iff, saturation_isLeast}`,
  `APZ.homogeneous_evaluation_form`, `APZ.ray_vanishing_components`, and `APZ.sl2_period_exists`
  (`APZ/MumfordTate.lean`, `APZ/Weights.lean`, `APZ/SL2.lean`).

## 2. Supporting Modules & Isolated `UNREFEREED` Companion (`APZ/`)

All `218` audited declarations in `PrintAxioms.lean` across `25` zero-sorry proof modules (`21`
unconditional `APZ/*.lean` + `RegistrySolution.lean` + `3` isolated `APZ/UNREFEREED/*.lean`, across
`27` `.lean` files total including `RegistryChallenge.lean` and `PrintAxioms.lean`) depend strictly
on `[propext, Classical.choice, Quot.sound]`:

- **Isolated `UNREFEREED` companion (`APZ/UNREFEREED/Inputs.lean`, `OptimalLifts.lean`,
  `WeightTransfer.lean`; NEVER imported by `RegistryChallenge.lean` or `RegistrySolution.lean`):**
  encodes the four Appendix A **UNREFEREED** December 7, 2026 pure Shimura inputs as explicit named
  `Prop` interfaces (zero Lean axioms) and derives conditional bounded-lift and Ackermann
  optimal-count consequences.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv` and `AUDIT_NOTES.md`:
- Conditional main **Theorems 1.1 and 1.2** and **Corollary 1.3**;
- **Lemma 3.4** (fiber dimension, defect equality, weakly-special density) and **Lemma 3.6**
  (effective Hecke-homomorphism reconstruction);
- Fundamental-discriminant divisibility in **Proposition 2.6(2)**, geometric identification of
  maximal compact subgroups, optimal-component pullback geometry, and the cusp-form dictionary.

## 4. Verification

Independently verified from a cold clone of the frozen bundle on Lean 4.35.0 (`zero` errors across
all `25` zero-sorry proof modules; `47` deliberate statement-side `sorry` placeholders confined to
`RegistryChallenge.lean`):

- **Cold `scripts/check.sh`:** `Build completed successfully` (`2,989` jobs, zero errors),
  `FROZEN_STATEMENTS_SHA256SUMS` `3/3 OK`, `Verified 218 axiom reports, including 47 comparator
  targets` strictly `[propext, Classical.choice, Quot.sound]`, clean git working tree.
- **Whole-Library Kernel Replay (`24/24` `APZ` modules + `7/7` export checkers):** `leanchecker`
  `.olean` replay (`24/24` modules accepted: `21` unconditional `APZ/*.lean` + `3` isolated
  `APZ/UNREFEREED/*.lean`) + `leanexport` (`545` safe constants, `missing=0`, `1` skipped
  unsafe/partial, `52,789` declaration records, `399,606,349` B, SHA-256 `15121293...`, axioms
  strictly `[Classical.choice, Quot.sound, propext]`) accepted by all `7/7` export checkers
  (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` `52,786`
  decls, bundled `nanoda` `54,903` decls, `con-leche --verified` `52,789` decls, `con-ron
  --verified` `52,789` decls, plus standalone `nanoda 0.4.32` `54,903` decls with zero typechecker
  errors).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, `7/7` kernels across all `47/47` targets,
  `"definition_names": []`):**
  1. Standard (`2,977` jobs): `Your solution is okay!`;
  2. External standalone `nanoda 0.4.32` (7th kernel): `Your solution is okay!`;
  3. `--paranoid` (all `6/6` bundled kernels: `Lean paranoid`, `lean4lean` `52,400` decls, bundled
     `nanoda`, `con-leche --verified` `52,403` decls, `con-ron --verified` `52,403` decls, `Lean
     default`): `Your solution is okay!`;
  4. Negative-control mutation (`complexDimension L J₀ = 1 -> 2` in `APZ.sl2_period_exists`):
     rejected (`exit 1`).
