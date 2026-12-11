/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.FinTrdeg

/-! Field-degree calculus for Proposition 2.7 and Lemma 3.5(2) of Paper A. -/

@[expose] public section
noncomputable section

namespace APZ.Degrees

open IntermediateField PureShimuraBounds Set
open scoped Cardinal IntermediateField

private abbrev CField := IntermediateField ℚ ℂ
private abbrev base {ι : Type} (t : ι → ℂ) := IntermediateField.adjoin ℚ (range t)

private theorem finite_of_rank_bound {F E : Type} [Field F] [Field E] [Algebra F E]
    {D : ℕ} (h : Module.rank F E ≤ D) : FiniteDimensional F E :=
  Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)

private theorem relrank_restrict (B : CField) (L : IntermediateField B ℂ) :
    B.relrank (L.restrictScalars ℚ) = Module.rank B L := by
  have h : B ≤ L.restrictScalars ℚ := fun x hx => L.algebraMap_mem ⟨x, hx⟩
  exact relrank_eq_rank_of_le h

/-- The actual Appendix A predicate, expressed using the relative rank of two
subfields of the same ambient field. A finite cardinal bound includes finiteness. -/
theorem finitelyGeneratedOfDegree_iff_relrank {K : IntermediateField ℚ ℂ} {D : ℕ} :
    FinitelyGeneratedOfDegree D K ↔
      ∃ (m : ℕ) (t : Fin m → ℂ), AlgebraicIndependent ℚ t ∧
        adjoin ℚ (range t) ≤ K ∧ (adjoin ℚ (range t)).relrank K ≤ D := by
  constructor
  · rintro ⟨m, t, L, ht, hfin, hd, rfl⟩
    refine ⟨m, t, ht, fun x hx => L.algebraMap_mem ⟨x, hx⟩, ?_⟩
    rw [relrank_restrict, ← Module.finrank_eq_rank]
    exact_mod_cast hd
  · rintro ⟨m, t, ht, h, hd⟩
    rw [relrank_eq_rank_of_le h] at hd
    have := finite_of_rank_bound hd
    refine ⟨m, t, extendScalars h, ht, inferInstance, ?_, rfl⟩
    rw [← Module.finrank_eq_rank] at hd
    exact_mod_cast hd

private theorem tower_bound {K L : CField} {D d : ℕ} (hK : FinitelyGeneratedOfDegree D K)
    (hle : K ≤ L) (hd : K.relrank L ≤ d) : FinitelyGeneratedOfDegree (D * d) L := by
  obtain ⟨m, t, ht, h, hD⟩ := finitelyGeneratedOfDegree_iff_relrank.mp hK
  refine finitelyGeneratedOfDegree_iff_relrank.mpr ⟨m, t, ht, h.trans hle, ?_⟩
  rw [← relrank_mul_relrank h hle, Nat.cast_mul]
  exact mul_le_mul' hD hd

/-- Proposition 2.7(1), with the exact finite extension degree. -/
theorem finite_extension {K : IntermediateField ℚ ℂ} {D : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (L : IntermediateField K ℂ) [FiniteDimensional K L] :
    FinitelyGeneratedOfDegree (Module.finrank K L * D) (L.restrictScalars ℚ) := by
  rw [Nat.mul_comm]
  apply tower_bound hK (fun x hx => L.algebraMap_mem ⟨x, hx⟩)
  rw [relrank_restrict, Module.finrank_eq_rank]

private theorem base_change {A K B : CField} {D : ℕ} (hAK : A ≤ K) (hAB : A ≤ B)
    (hd : A.relrank K ≤ D) : B.relrank (B ⊔ K) ≤ D := by
  let : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
  have : IsScalarTower A B ℂ := .of_algebraMap_eq' rfl
  rw [relrank_eq_rank_of_le hAK] at hd
  have := finite_of_rank_bound hd
  have := Algebra.IsAlgebraic.of_finite A (extendScalars hAK)
  have h := adjoin_rank_le_of_isAlgebraic_right B (extendScalars hAK)
  have he : (adjoin B (K : Set ℂ)).restrictScalars ℚ = B ⊔ K := by
    rw [restrictScalars_adjoin_eq_sup, adjoin_self]
  rw [← he, relrank_restrict]
  exact h.trans hd

/-- Proposition 2.7(2) when one factor is a number field. -/
theorem compositum_number_field {K N : IntermediateField ℚ ℂ} {D D₀ : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) [FiniteDimensional ℚ N]
    (hN : Module.finrank ℚ N ≤ D₀) : FinitelyGeneratedOfDegree (D₀ * D) (N ⊔ K) := by
  rw [sup_comm, Nat.mul_comm]
  apply tower_bound hK le_sup_left
  apply base_change (A := ⊥) bot_le bot_le
  rw [relrank_bot_left, ← Module.finrank_eq_rank]
  exact_mod_cast hN

/-- Proposition 2.7(1), adjoining a root of a nonzero rational polynomial. -/
theorem adjoin_root {K : IntermediateField ℚ ℂ} {D R : ℕ} (hK : FinitelyGeneratedOfDegree D K)
    {ξ : ℂ} {p : Polynomial ℚ} (hp : p ≠ 0) (hξ : Polynomial.aeval ξ p = 0)
    (hd : p.natDegree ≤ R) :
    FinitelyGeneratedOfDegree (R * D) ((adjoin K {ξ}).restrictScalars ℚ) := by
  have hint : IsIntegral ℚ ξ := (show IsAlgebraic ℚ ξ from ⟨p, hp, hξ⟩).isIntegral
  have := adjoin.finiteDimensional hint
  rw [restrictScalars_adjoin_eq_sup, sup_comm]
  apply compositum_number_field hK
  rw [adjoin.finrank hint]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ ξ hξ) hp).trans hd

private theorem of_finite_family {ι : Type} [Finite ι] {x : ι → ℂ} {K : CField} {D : ℕ}
    (hx : AlgebraicIndependent ℚ x) (hle : base x ≤ K) (hd : (base x).relrank K ≤ D) :
    FinitelyGeneratedOfDegree D K := by
  classical
  let _ := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  refine finitelyGeneratedOfDegree_iff_relrank.mpr
    ⟨_, x ∘ e, hx.comp e e.injective, ?_, ?_⟩ <;> rwa [e.surjective.range_comp]

/-- Adjoining a finite algebraically independent family over K preserves its bound D. -/
theorem purely_transcendental {K : IntermediateField ℚ ℂ} {D : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) {ι : Type} [Finite ι] {y : ι → ℂ}
    (hy : AlgebraicIndependent K y) :
    FinitelyGeneratedOfDegree D ((adjoin K (range y)).restrictScalars ℚ) := by
  obtain ⟨m, x, hx, hxK, hd⟩ := finitelyGeneratedOfDegree_iff_relrank.mp hK
  have hxmem : range x ⊆ range (algebraMap K ℂ) :=
    fun z hz => ⟨⟨z, hxK (subset_adjoin ℚ _ hz)⟩, rfl⟩
  apply of_finite_family (hx.sumElim_of_tower hxmem hy)
  all_goals simp only [base, Sum.elim_range, adjoin_union, restrictScalars_adjoin_eq_sup]
  · exact sup_le_sup le_rfl hxK |>.trans_eq (sup_comm _ _)
  · have h := base_change hxK (le_sup_right : base x ≤ base y ⊔ base x) hd
    rwa [sup_assoc, sup_of_le_right hxK, sup_comm (base y) K] at h

private theorem relrank_range {F : Type} [Field F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) {ι : Type} (t : ι → L) :
    (adjoin F (range (L.val ∘ t))).relrank L = Module.rank (adjoin F (range t)) L := by
  rw [Set.range_comp, ← adjoin_map, ← relrank_top_right]
  conv_lhs => arg 2; rw [← L.fieldRange_val, AlgHom.fieldRange_eq_map]
  exact relrank_map_map _ _ _

/-- Any relative transcendence basis in a finitely generated extension gives the
exact relative-degree factor, including when the basis is empty. -/
theorem relative_transcendence_basis {K : IntermediateField ℚ ℂ} {D : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (L : IntermediateField K ℂ)
    [Algebra.EssFiniteType K L] {ι : Type} {t : ι → L} (ht : IsTranscendenceBasis K t) :
    FinitelyGeneratedOfDegree (D * Module.finrank (adjoin K (range t)) L)
      (L.restrictScalars ℚ) := by
  have := finite_of_isTranscendenceBasis ht
  have := ht.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp K (adjoin K (range t)) L
  have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := ↥(adjoin K (range t))) (E := ↥L)
  let y := L.val ∘ t
  have hy : AlgebraicIndependent K y := ht.1.map L.val.injective.injOn
  apply tower_bound (purely_transcendental hK hy)
  · change adjoin K (range y) ≤ L
    exact adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (t i).property)
  · change (adjoin K (range y)).relrank L ≤ _
    rw [relrank_range L t, Module.finrank_eq_rank]

/-- Lemma 3.5(2) for the actual coordinate field K_V(c), with its chosen t₀.
The field estimate holds for arbitrary coordinate tuples. -/
theorem coordinate_field_relative_degree {K : IntermediateField ℚ ℂ} {D r : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (c : Fin r → ℂ)
    {ι : Type} {t₀ : ι → adjoin K (range c)} (ht₀ : IsTranscendenceBasis K t₀) :
    FinitelyGeneratedOfDegree
      (D * Module.finrank (adjoin K (range t₀)) (adjoin K (range c)))
      ((adjoin K (range c)).restrictScalars ℚ) := by
  have : Finite (range c) := Set.finite_coe_iff.mpr (Set.finite_range c)
  exact relative_transcendence_basis hK _ ht₀

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem algebraic_over_generators {E : CField} {ι : Type} (x : ι → E) {D : ℕ}
    (hd : (base (E.val ∘ x)).relrank E ≤ D) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (range x)) E := by
  rw [base, relrank_range E x] at hd
  have := finite_of_rank_bound hd
  have := Algebra.IsAlgebraic.of_finite (adjoin ℚ (range x)) E
  exact Algebra.IsAlgebraic.trans _ (adjoin ℚ (range x)) E

private theorem trdeg_of_witness {E : CField} {ι : Type} {x : ι → ℂ} {D : ℕ}
    (hx : AlgebraicIndependent ℚ x) (hle : base x ≤ E) (hd : (base x).relrank E ≤ D) :
    Cardinal.mk ι = Algebra.trdeg ℚ E := by
  let y : ι → E := fun i => ⟨x i, hle (subset_adjoin ℚ _ (mem_range_self i))⟩
  have hy : AlgebraicIndependent ℚ y := (E.val.algebraicIndependent_iff E.val.injective).mp hx
  exact (hy.isTranscendenceBasis_iff_isAlgebraic.mpr (algebraic_over_generators y hd)).cardinalMk_eq_trdeg

set_option maxHeartbeats 600000 in
private theorem independent_of_trdeg {E : CField} {ι : Type} [Finite ι] {x : ι → ℂ} {D : ℕ}
    (hle : base x ≤ E) (hd : (base x).relrank E ≤ D) (hc : Cardinal.mk ι ≤ Algebra.trdeg ℚ E) :
    AlgebraicIndependent ℚ x := by
  let y : ι → E := fun i => ⟨x i, hle (subset_adjoin ℚ _ (mem_range_self i))⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (range y)) E :=
    algebraic_over_generators y (D := D) hd
  have hy : IsTranscendenceBasis ℚ y :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y hc
  change AlgebraicIndependent ℚ (E.val ∘ y)
  exact (E.val.algebraicIndependent_iff (x := y) E.val.injective).mpr hy.1

/-- Proposition 2.7(2), using precisely the paper's transcendence-degree additivity.
The finite-rank estimate over the joint generators is valid before independence
is known. Their cardinality then forces them to form a transcendence basis. -/
theorem compositum_of_trdeg_add {K L : IntermediateField ℚ ℂ} {D₁ D₂ : ℕ}
    (hK : FinitelyGeneratedOfDegree D₁ K) (hL : FinitelyGeneratedOfDegree D₂ L)
    (hdisj : Algebra.trdeg ℚ ↥(K ⊔ L) = Algebra.trdeg ℚ K + Algebra.trdeg ℚ L) :
    FinitelyGeneratedOfDegree (D₁ * D₂) (K ⊔ L) := by
  obtain ⟨m, x, hx, hxK, hDx⟩ := finitelyGeneratedOfDegree_iff_relrank.mp hK
  obtain ⟨n, y, hy, hyL, hDy⟩ := finitelyGeneratedOfDegree_iff_relrank.mp hL
  let z := Sum.elim x y
  have hz : base z = base x ⊔ base y := by rw [base, Sum.elim_range, adjoin_union]
  have hle : base z ≤ K ⊔ L := hz ▸ sup_le_sup hxK hyL
  have h₁ : (base x ⊔ base y).relrank (K ⊔ base y) ≤ D₁ := by
    have h := base_change hxK (le_sup_left : base x ≤ base x ⊔ base y) hDx
    rwa [sup_right_comm, sup_of_le_right hxK] at h
  have h₂ : (K ⊔ base y).relrank (K ⊔ L) ≤ D₂ := by
    have h := base_change hyL (le_sup_right : base y ≤ K ⊔ base y) hDy
    rwa [sup_assoc, sup_of_le_right hyL] at h
  have hdeg : (base z).relrank (K ⊔ L) ≤ ↑(D₁ * D₂) := by
    rw [hz, ← relrank_mul_relrank (sup_le_sup_right hxK (base y)) (sup_le_sup_left hyL K),
      Nat.cast_mul]
    exact mul_le_mul' h₁ h₂
  have hcard : Cardinal.mk (Fin m ⊕ Fin n) = Algebra.trdeg ℚ ↥(K ⊔ L) := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id, hdisj, trdeg_of_witness hx hxK hDx,
      trdeg_of_witness hy hyL hDy]
  exact of_finite_family (independent_of_trdeg hle hdeg hcard.le) hle hdeg

/-- Lemma 3.5(2), number-field coordinate corollary. -/
theorem coordinate_field_number_field {K : IntermediateField ℚ ℂ} {D D₀ r : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (c : Fin r → ℂ) [FiniteDimensional ℚ (adjoin ℚ (range c))]
    (hc : Module.finrank ℚ (adjoin ℚ (range c)) ≤ D₀) :
    FinitelyGeneratedOfDegree (D * D₀) ((adjoin K (range c)).restrictScalars ℚ) := by
  rw [restrictScalars_adjoin_eq_sup, sup_comm, Nat.mul_comm]
  exact compositum_number_field hK hc

/-- Lemma 3.5(2), algebraically disjoint coordinate corollary. -/
theorem coordinate_field_of_trdeg_add {K : IntermediateField ℚ ℂ} {D D₀ r : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (c : Fin r → ℂ)
    (hc : FinitelyGeneratedOfDegree D₀ (adjoin ℚ (range c)))
    (hdisj : Algebra.trdeg ℚ ↥(K ⊔ adjoin ℚ (range c)) =
      Algebra.trdeg ℚ K + Algebra.trdeg ℚ (adjoin ℚ (range c))) :
    FinitelyGeneratedOfDegree (D * D₀) ((adjoin K (range c)).restrictScalars ℚ) := by
  rw [restrictScalars_adjoin_eq_sup]
  exact compositum_of_trdeg_add hK hc hdisj

end APZ.Degrees
