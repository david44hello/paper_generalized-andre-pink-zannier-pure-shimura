# Pure Shimura Lie-Lattice Engine, Direct-Sum Index Bounds, Petersson Frames, Finite-Index Descent, Complexity Transfers, and Field-Degree Calculus — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.06 (December 10, 2026)  
**Paper:** *Effective and Uniform Generalized André–Pink–Zannier in All Pure Shimura Varieties* (27 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25076927 (v1.06: https://doi.org/10.5281/zenodo.25076928)  
**Hexagon:** https://hexagonmath.org/2612.01192

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the Lie-theoretic,
automorphic, Cramér–Hadamard complexity-transfer, and field-degree engine underlying *Effective and
Uniform Generalized André–Pink–Zannier in All Pure Shimura Varieties* (`v1.06`):

- **47 standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 750
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 47 deliberate
  statement-side `sorry` placeholders):**
  1. **Factored Lie-lattice & direct-sum structure laws (7):** `APZ.PureShimura.{coordinate_add_lie,
     coordinate_lie_add, coordinate_lie_self, coordinate_leibniz, realSpan_bracket_closed}` and
     `APZ.ProductIndex.{directSum_alt, directSum_jac}`.
  2. **Proposition 2.2(1)–(2) (2):** `cartan_structure` (Cartan involution, Killing form,
     semisimplicity) and `cartan_reductivity` (automatic reductivity of rational subalgebras
     meeting the domain).
  3. **Proposition 2.3(1)–(2), eq. `(2.8)`, & Lemma 3.3(1) (10):** direct-sum dimension & domain
     splitting (`complexDimension_directSum`, `hermitianDomain_directSum_iff`), congruence
     vanishing (`congruence_off_diagonal_zero`), level-3 bounds (`index_level_three`,
     `product_level_three`, `index_directSum`, `square_small`, `square_level_three`), sharp
     factorial product index bound `SimpleAtoms.productIndex_factorial` (`(N/3)! * ∏ s_a`), and
     doubled level-3 index bound `SimpleAtoms.square_level_three_index`.
  4. **Proposition 2.4(1) (4):** constant real adjoint rank (`adjoint_rank_on_domain`), eigenframe
     existence (`exists_frame_of_mem_hermitianDomain`), and Petersson norm descent & boundedness
     (`IsForm.petersson_descends`, `IsForm.existsUnique_bounded_petersson`).
  5. **Proposition 2.5(1)–(2) & eq. `(2.9)` (5):** finite-index closed-set descent
     (`closed_iff_invariant_and_subgroupClosed`), separating form descent
     (`IsForm.exists_descended_separator`), special-lift equivalence (`special_lift_iff`), and
     complexity equivalence & minimum attainment (`complexity_lift_iff`,
     `special_complexity_minimum`).
  6. **Proposition 2.6(1)–(4) & eqs. `(2.10)`–`(2.12)` (8):** Cramér–Hadamard transfer
     (`cramer_basis_transfer`, `graph_basis_height`), Hecke graph index bound
     (`Hecke.hecke_graph_index_bound`), CM quadratic discriminant & period-lattice endomorphism
     (`cm_discriminant_transfer`), primitive isogeny determinant bound `≤ 3√3 ω³`
     (`Isogeny.exists_primitive_isogeny_of_graph_span`), and orthogonal fixed-lattice discriminant
     transfer from Appendix A `ComplexityAtMost` (`bounded_kernel_generators`,
     `orthogonal_fixed_discriminant`, `complexityAtMost_orthogonal_transfer`).
  7. **Proposition 2.7(1)–(2) eq. `(2.13)` & Lemma 3.5(1)–(2) (6):** finitely generated
     field-degree calculus (`Degrees.{finite_extension, adjoin_root, compositum_number_field,
     compositum_of_trdeg_add, coordinate_field_relative_degree}`) and Segre fiber equations
     (`Segre.fiber_equations`).
  8. **Sections 3.1 & 4 & Non-Vacuity (5):** Mumford–Tate minimum rational Lie subalgebra and least
     special saturation (`MumfordTate.{mtLie_le_iff, saturation_isLeast}`), homogeneous weight
     transfer (`homogeneous_evaluation_form`), ray vanishing (`ray_vanishing_components`), and a
     concrete rank-three `SL_2` period witness (`sl2_period_exists`).
- **Supporting modules & isolated `UNREFEREED` companion (`lean/APZ/`, `25` zero-sorry proof
  modules across `27` `.lean` files total, `218` audited declarations in `lean/PrintAxioms.lean`):**
  - `21` unconditional modules under `lean/APZ/` plus `RegistrySolution.lean` prove all `47`
    compared targets and supporting algebraic lemmas strictly on `[propext, Classical.choice,
    Quot.sound]`.
  - `3` strictly isolated conditional companion modules (`lean/APZ/UNREFEREED/Inputs.lean`,
    `OptimalLifts.lean`, `WeightTransfer.lean`; NEVER imported by `RegistryChallenge.lean` or
    `RegistrySolution.lean`) record the four Appendix A **UNREFEREED** December 7, 2026 pure
    Shimura inputs as explicit `Prop` interfaces (zero Lean axioms) and prove bounded-lift and
    Ackermann optimal-count consequences conditionally.

All proof modules build with **zero errors, zero `sorry`, zero custom Lean axioms, and zero
`native_decide`**, depending strictly on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator
scaffolding containing strictly the `47` deliberate `sorry` placeholders.

**Not formalized in Lean:** Conditional main **Theorems 1.1 and 1.2** and **Corollary 1.3**,
**Lemma 3.4** (fiber dimension and weakly-special density), **Lemma 3.6** (effective
Hecke-homomorphism reconstruction), fundamental-discriminant divisibility in **Proposition 2.6(2)**,
geometric identification of maximal compact subgroups, optimal-component pullback geometry, and the
cusp-form dictionary.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`APZ/`), isolated companion (`APZ/UNREFEREED/`), standalone
  Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`,
  `WHAT_TO_READ.md`, and verification script (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
