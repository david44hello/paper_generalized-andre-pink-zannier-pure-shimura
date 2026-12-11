/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import APZ.LieBridge
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.Lie.CartanCriterion

@[expose] public section
noncomputable section
namespace APZ.PureShimura
open Matrix
variable {n : ℕ} (L : LieLattice n)
section Killing
variable (K : Type) [Field K] [CharZero K]

/-- The matrix in the frozen definitions represents the intrinsic Killing form. -/
theorem killingForm_eq_matrix :
    (killingForm K (Carrier L K) : LinearMap.BilinForm K (Fin n → K)) =
      (killingMatrix L K).toBilin' := by
  apply LinearMap.BilinForm.toMatrix'.injective
  rw [LinearMap.BilinForm.toMatrix'_toBilin']
  ext i j
  let e (k : Fin n) : Carrier L K := Pi.single k (1 : K)
  change killingForm K (Carrier L K) (e i) (e j) = _
  rw [killingForm_apply_apply]
  have hs (k : Fin n) : adjointMatrix L K (Pi.single k (1 : K)) = (L.c k).map (Int.cast : ℤ → K) := by
    classical
    simp [adjointMatrix, Pi.single_apply, ite_smul]
  change LinearMap.trace K (Fin n → K)
    ((adjointMatrix L K (Pi.single i 1)).toLin' ∘ₗ (adjointMatrix L K (Pi.single j 1)).toLin') = _
  rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, hs, hs]
  simp [killingMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem carrier_semisimple_of_det (hd : (killingMatrix L K).det ≠ 0) :
    LieAlgebra.IsSemisimple K (Carrier L K) := by
  have hn : (killingForm K (Carrier L K)).Nondegenerate := by
    rw [killingForm_eq_matrix]
    exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ hd
  let _ : LieAlgebra.IsKilling K (Carrier L K) := ⟨by
    apply eq_bot_iff.mpr
    intro x hx
    exact hn.2 x fun y => (LieIdeal.mem_killingCompl K (Carrier L K) ⊤).mp hx y trivial⟩
  infer_instance

end Killing

def cartanK (J : Fin n → ℝ) := LinearMap.ker (adjointMatrix L ℝ J).mulVecLin
def cartanP (J : Fin n → ℝ) := LinearMap.ker ((adjointMatrix L ℝ J) ^ 2 + 1).mulVecLin

variable {L : LieLattice n}
variable {J : Fin n → ℝ}

theorem mem_cartanK {x : Fin n → ℝ} : x ∈ cartanK L J ↔ (adjointMatrix L ℝ J) *ᵥ x = 0 := Iff.rfl

theorem mem_cartanP {x : Fin n → ℝ} : x ∈ cartanP L J ↔ (adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ x) = -x := by
  change ((adjointMatrix L ℝ J) ^ 2 + 1) *ᵥ x = 0 ↔ _
  rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, add_eq_zero_iff_eq_neg]

theorem ad_cube_apply (h : J ∈ periodPoints L) (x : Fin n → ℝ) :
    (adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ x)) = -((adjointMatrix L ℝ J) *ᵥ x) := by
  have hc := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ x) h.1
  simpa only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] using hc

theorem cartanMatrix_involution (h : J ∈ periodPoints L) :
    cartanMatrix L J * cartanMatrix L J = 1 := by
  have hc : (adjointMatrix L ℝ J)^3 = -(adjointMatrix L ℝ J) := h.1
  have h4 : (adjointMatrix L ℝ J)^2 * (adjointMatrix L ℝ J)^2 = -((adjointMatrix L ℝ J)^2) := by
    rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_succ, hc, neg_mul, sq]
  simp only [cartanMatrix, two_smul, add_mul, mul_add, one_mul, mul_one, h4]
  abel

theorem cartan_isCompl (h : J ∈ periodPoints L) : IsCompl (cartanK L J) (cartanP L J) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hk hp
    rw [mem_cartanK] at hk
    simpa [mem_cartanP, hk] using hp
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let y := (adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ x)
    refine Submodule.mem_sup.mpr ⟨x + y, ?_, -y, ?_, by abel⟩
    · rw [mem_cartanK, mulVec_add]
      simp only [y, ad_cube_apply h, add_neg_cancel]
    · rw [mem_cartanP, mulVec_neg, mulVec_neg, neg_neg]
      simp only [y, ad_cube_apply h ((adjointMatrix L ℝ J) *ᵥ x), neg_neg]

theorem cartanMatrix_apply (x : Fin n → ℝ) :
    cartanMatrix L J *ᵥ x = x + (2 : ℝ) • ((adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ x)) := by
  rw [cartanMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]

theorem cartanMatrix_on_k {x : Fin n → ℝ} (hx : x ∈ cartanK L J) : cartanMatrix L J *ᵥ x = x := by
  simp [cartanMatrix_apply, mem_cartanK.mp hx]

theorem cartanMatrix_on_p {x : Fin n → ℝ} (hx : x ∈ cartanP L J) : cartanMatrix L J *ᵥ x = -x := by
  rw [cartanMatrix_apply, mem_cartanP.mp hx, two_smul]
  abel

theorem cartan_killing_negative (h : J ∈ periodPoints L) {x : Fin n → ℝ}
    (hx : x ∈ cartanK L J) (hn : x ≠ 0) : x ⬝ᵥ (killingMatrix L ℝ *ᵥ x) < 0 := by
  have hp := h.2.dotProduct_mulVec_pos hn
  change 0 < star x ⬝ᵥ (-(killingMatrix L ℝ * cartanMatrix L J) *ᵥ x) at hp
  simpa [neg_mulVec, ← mulVec_mulVec, cartanMatrix_on_k hx] using hp

theorem cartan_killing_positive (h : J ∈ periodPoints L) {x : Fin n → ℝ}
    (hx : x ∈ cartanP L J) (hn : x ≠ 0) : 0 < x ⬝ᵥ (killingMatrix L ℝ *ᵥ x) := by
  have hp := h.2.dotProduct_mulVec_pos hn
  change 0 < star x ⬝ᵥ (-(killingMatrix L ℝ * cartanMatrix L J) *ᵥ x) at hp
  simpa [neg_mulVec, ← mulVec_mulVec, cartanMatrix_on_p hx, mulVec_neg] using hp

theorem killing_det_real_ne_zero (h : J ∈ periodPoints L) : (killingMatrix L ℝ).det ≠ 0 := by
  have hn := h.2.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul] at hn
  exact fun he => hn (by simp [he])

theorem killing_det_rat_ne_zero (h : J ∈ periodPoints L) : (killingMatrix L ℚ).det ≠ 0 := by
  have hr := killing_det_real_ne_zero h
  have hm : (Rat.castHom ℝ).mapMatrix (killingMatrix L ℚ) = killingMatrix L ℝ := by
    ext i j
    simp [killingMatrix, RingHom.mapMatrix_apply]
  rwa [← hm, ← RingHom.map_det, ne_eq, map_eq_zero] at hr

/-- The cubic identity for a derivation implies bracket preservation for its Cartan polynomial. -/
theorem cartanMatrix_map_bracket (h : J ∈ periodPoints L) (x y : Fin n → ℝ) :
    cartanMatrix L J *ᵥ (adjointMatrix L ℝ x *ᵥ y) =
      adjointMatrix L ℝ (cartanMatrix L J *ᵥ x) *ᵥ (cartanMatrix L J *ᵥ y) := by
  let j : Carrier L ℝ := J
  let D := LieAlgebra.ad ℝ (Carrier L ℝ) j
  have der (a b : Carrier L ℝ) : D ⁅a,b⁆ = ⁅D a,b⁆ + ⁅a,D b⁆ := leibniz_lie j a b
  have cub (a : Carrier L ℝ) : D (D (D a)) = -D a := ad_cube_apply h a
  -- Expand the cubic identity on a bracket, then cancel the two pure cubic terms.
  have crossTerm (a b : Carrier L ℝ) : ⁅D (D a),D b⁆ + ⁅D a,D (D b)⁆ = 0 := by
    have he := cub ⁅a,b⁆
    simp only [der, map_add, cub, neg_lie, lie_neg] at he
    linear_combination (norm := module) (1 / 3 : ℝ) • he
  have cross (a b : Carrier L ℝ) : ⁅D (D a), D (D b)⁆ = ⁅D a,D b⁆ := by
    have he := crossTerm a (D b)
    simpa only [cub, lie_neg, ← sub_eq_add_neg, sub_eq_zero] using he
  simp only [cartanMatrix_apply]
  let a : Carrier L ℝ := x
  let b : Carrier L ℝ := y
  change ⁅a,b⁆ + (2 : ℝ) • D (D ⁅a,b⁆) =
    ⁅a + (2 : ℝ) • D (D a), b + (2 : ℝ) • D (D b)⁆
  simp only [der, map_add, add_lie, lie_add, smul_lie, lie_smul, cross]
  module

/-- Coordinate extension from the rational lattice to the real ambient space. -/
def realCoords (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

/-- The exact real span occurring in the frozen definition of `domain`. -/
def realSpan (W : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (realCoords '' (W : Set (Fin n → ℚ)))

theorem realCoords_bracket (x y : Fin n → ℚ) :
    realCoords (adjointMatrix L ℚ x *ᵥ y) =
      adjointMatrix L ℝ (realCoords x) *ᵥ realCoords y := by
  funext i
  simp [realCoords, adjointMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply]

private def coordBracketLinear (K : Type) [Field K] :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  Matrix.toLin'.toLinearMap.comp (adjointLinear L K)

private theorem span_bracket_mem {U W : Submodule ℚ (Fin n → ℚ)} {T : Submodule ℝ (Fin n → ℝ)}
    (h : ∀ x ∈ U, ∀ y ∈ W, realCoords (adjointMatrix L ℚ x *ᵥ y) ∈ T)
    {x y : Fin n → ℝ} (hx : x ∈ realSpan U) (hy : y ∈ realSpan W) :
    adjointMatrix L ℝ x *ᵥ y ∈ T := by
  let b := coordBracketLinear (L := L) ℝ
  have right (u : Fin n → ℚ) (hu : u ∈ U) : realSpan W ≤ T.comap (b (realCoords u)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change adjointMatrix L ℝ (realCoords u) *ᵥ realCoords v ∈ T
    rw [← realCoords_bracket]
    exact h u hu v hv
  have left : realSpan U ≤ T.comap (b.flip y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact right u hu hy
  exact left hx

variable (U : LieSubalgebra ℚ (Carrier L ℚ))

/-- Underlying rational coordinate space of an ideal inside a subalgebra. -/
def idealCoords (I : LieIdeal ℚ U) : Submodule ℚ (Fin n → ℚ) :=
  I.toSubmodule.map U.toSubmodule.subtype

theorem realSpan_ideal_stable (I : LieIdeal ℚ U) {x y : Fin n → ℝ}
    (hx : x ∈ realSpan U.toSubmodule) (hy : y ∈ realSpan (idealCoords U I)) :
    adjointMatrix L ℝ x *ᵥ y ∈ realSpan (idealCoords U I) := by
  apply span_bracket_mem (L := L) _ hx hy
  rintro a ha _ ⟨b, hb, rfl⟩
  apply Submodule.subset_span
  exact ⟨_, ⟨⁅(⟨a, ha⟩ : U), b⁆, I.lie_mem hb, rfl⟩, rfl⟩

theorem realSpan_derived_bracket {x y : Fin n → ℝ}
    (hx : x ∈ realSpan U.toSubmodule) (hy : y ∈ realSpan U.toSubmodule) :
    adjointMatrix L ℝ x *ᵥ y ∈ realSpan (idealCoords U (LieAlgebra.derivedSeries ℚ U 1)) := by
  apply span_bracket_mem (L := L) _ hx hy
  intro a ha b hb
  apply Submodule.subset_span
  refine ⟨_, ⟨⁅(⟨a,ha⟩ : U), (⟨b,hb⟩ : U)⁆, ?_, rfl⟩, rfl⟩
  exact LieSubmodule.lie_mem_lie (I := (⊤ : LieIdeal ℚ U)) (N := ⊤) trivial trivial

theorem realSpan_center_le_k {J₀ : Fin n → ℝ} (h : J ∈ domain L J₀ U.toSubmodule) :
    realSpan (idealCoords U (LieAlgebra.center ℚ U)) ≤ cartanK L J := by
  intro z hz
  apply mem_cartanK.mpr
  change adjointMatrix L ℝ J *ᵥ z ∈ (⊥ : Submodule ℝ (Fin n → ℝ))
  apply span_bracket_mem (L := L) _ h.2 hz
  rintro x hx _ ⟨b, hb, rfl⟩
  have he := (LieModule.mem_maxTrivSubmodule ℚ U U b).mp hb (⟨x,hx⟩ : U)
  have he' : adjointMatrix L ℚ x *ᵥ (b : Carrier L ℚ) = 0 := congrArg Subtype.val he
  change realCoords (adjointMatrix L ℚ x *ᵥ (b : Carrier L ℚ)) = 0
  rw [he']
  ext i
  simp [realCoords]

theorem realSpan_derived_inf_p {J₀ : Fin n → ℝ} (h : J ∈ domain L J₀ U.toSubmodule) :
    realSpan U.toSubmodule ⊓ cartanP L J =
      realSpan (idealCoords U (LieAlgebra.derivedSeries ℚ U 1)) ⊓ cartanP L J := by
  have inc (I : LieIdeal ℚ U) : realSpan (idealCoords U I) ≤ realSpan U.toSubmodule := by
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨b, _, rfl⟩, rfl⟩
    exact ⟨_, b.property, rfl⟩
  apply le_antisymm _ (inf_le_inf_right _ (inc _))
  rintro x ⟨hu, hp⟩
  refine ⟨?_, hp⟩
  have h₁ := realSpan_derived_bracket U h.2 hu
  have h₂ := realSpan_derived_bracket U h.2 (inc _ h₁)
  rwa [mem_cartanP.mp hp, Submodule.neg_mem_iff] at h₂

/-- The ambient Killing form, restricted to the rational subalgebra. -/
def ambientKilling (U : LieSubalgebra ℚ (Carrier L ℚ)) : LinearMap.BilinForm ℚ U :=
  (killingForm ℚ (Carrier L ℚ)).restrict U.toSubmodule

theorem ambientKilling_invariant : (ambientKilling U).lieInvariant U := by
  intro x y z
  exact LieModule.traceForm_apply_lie_apply' ℚ (Carrier L ℚ) (Carrier L ℚ) x.val y.val z.val

theorem ambientKilling_symm : (ambientKilling U).IsSymm :=
  ⟨fun x y => LieModule.traceForm_comm ℚ (Carrier L ℚ) (Carrier L ℚ) x.val y.val⟩

private theorem cast_ambientKilling (x y : U) :
    ((ambientKilling U x y : ℚ) : ℝ) =
      (killingMatrix L ℝ).toBilin' (realCoords x.val) (realCoords y.val) := by
  let a : Fin n → ℚ := x.val
  let b : Fin n → ℚ := y.val
  have he := congrArg (fun B : LinearMap.BilinForm ℚ (Fin n → ℚ) => B a b)
    (killingForm_eq_matrix L ℚ)
  change ambientKilling U x y = (killingMatrix L ℚ).toBilin' a b at he
  rw [he]
  change (((killingMatrix L ℚ).toBilin' a b : ℚ) : ℝ) =
    (killingMatrix L ℝ).toBilin' (realCoords a) (realCoords b)
  simp [Matrix.toBilin'_apply', realCoords, killingMatrix, Matrix.mulVec, dotProduct]

/-- Every rational ideal of a subalgebra meeting the domain has a complementary rational ideal. -/
theorem ideal_cartan_complement {J₀ : Fin n → ℝ} (h : J ∈ domain L J₀ U.toSubmodule)
    (I : LieIdeal ℚ U) :
    IsCompl I (LieAlgebra.InvariantForm.orthogonal (ambientKilling U) (ambientKilling_invariant U) I) := by
  rw [← LieSubmodule.isCompl_toSubmodule, LieAlgebra.InvariantForm.orthogonal_toSubmodule,
    LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (ambientKilling_symm U).isRefl]
  apply Submodule.disjoint_def.mpr
  intro x hx ho
  let v := realCoords x.val
  have hv : v ∈ realSpan (idealCoords U I) :=
    Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hA {w} (hw : w ∈ realSpan (idealCoords U I)) := realSpan_ideal_stable U I h.2 hw
  have ht : cartanMatrix L J *ᵥ v ∈ realSpan (idealCoords U I) := by
    rw [cartanMatrix_apply]
    exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ (hA (hA hv)))
  have hker : realSpan (idealCoords U I) ≤
      LinearMap.ker ((killingMatrix L ℝ).toBilin' v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change (killingMatrix L ℝ).toBilin' (realCoords x.val) (realCoords y.val) = 0
    rw [← cast_ambientKilling, (ambientKilling_symm U).eq x y]
    exact_mod_cast ho y hy
  have hz := hker ht
  change (killingMatrix L ℝ).toBilin' v (cartanMatrix L J *ᵥ v) = 0 at hz
  rw [Matrix.toBilin'_apply'] at hz
  have hp : J ∈ periodPoints L := connectedComponentIn_subset _ _ h.1
  by_contra hn
  have hvn : v ≠ 0 := by
    intro he
    apply hn
    apply Subtype.ext
    change (x.val : Fin n → ℚ) = 0
    funext i
    exact_mod_cast (show ((x.val : Fin n → ℚ) i : ℝ) = 0 from congrFun he i)
  have hpos := hp.2.dotProduct_mulVec_pos hvn
  change 0 < star v ⬝ᵥ (-(killingMatrix L ℝ * cartanMatrix L J) *ᵥ v) at hpos
  simp [neg_mulVec, ← mulVec_mulVec, hz] at hpos

theorem realSpan_bracket_closed {x y : Fin n → ℝ}
    (hx : x ∈ realSpan U.toSubmodule) (hy : y ∈ realSpan U.toSubmodule) :
    adjointMatrix L ℝ x *ᵥ y ∈ realSpan U.toSubmodule := by
  apply span_bracket_mem (L := L) _ hx hy
  intro a ha b hb
  exact Submodule.subset_span ⟨_, U.lie_mem ha hb, rfl⟩

/-- The frozen real span is a Lie subalgebra in the coordinate bridge. -/
def realSpanLie : LieSubalgebra ℝ (Carrier L ℝ) where
  toSubmodule := realSpan U.toSubmodule
  lie_mem' := realSpan_bracket_closed U

theorem real_center_in_k {J₀ : Fin n → ℝ} (h : J ∈ domain L J₀ U.toSubmodule)
    {z : realSpanLie U} (hz : z ∈ LieAlgebra.center ℝ (realSpanLie U)) :
    z.val ∈ cartanK L J := by
  exact congrArg Subtype.val (hz (⟨J,h.2⟩ : realSpanLie U))

section Complemented
open LieAlgebra LieSubmodule
variable {E : Type} [LieRing E] [LieAlgebra ℚ E]
variable (hc : ∀ I : LieIdeal ℚ E, ∃ T, IsCompl I T)
include hc

private theorem abelian_ideal_central (I : LieIdeal ℚ E) (hi : ⁅I,I⁆ = ⊥) :
    I ≤ center ℚ E := by
  obtain ⟨T, ht⟩ := hc I
  have hTI : ⁅T,I⁆ = ⊥ := eq_bot_iff.mpr ((lie_le_inf T I).trans ht.symm.inf_eq_bot.le)
  have htop : ⁅(⊤ : LieIdeal ℚ E),I⁆ = ⊥ := by
    rw [← ht.sup_eq_top, sup_lie, hi, hTI, bot_sup_eq]
  intro x hx y
  exact (lie_eq_bot_iff _ _).mp htop y trivial x hx

private theorem center_disjoint_derived : Disjoint (center ℚ E) (derivedSeries ℚ E 1) := by
  obtain ⟨T, ht⟩ := hc (center ℚ E)
  have right (I : LieIdeal ℚ E) : ⁅I,center ℚ E⁆ = ⊥ := LieModule.ideal_oper_maxTrivSubmodule_eq_bot _ _ _ _
  have left (I : LieIdeal ℚ E) : ⁅center ℚ E,I⁆ = ⊥ := (lie_comm _ _).trans (right I)
  apply ht.disjoint.mono_right
  change ⁅(⊤ : LieIdeal ℚ E),⊤⁆ ≤ T
  rw [← ht.sup_eq_top, lie_sup, right, bot_sup_eq, sup_lie, left, bot_sup_eq]
  exact lie_le_inf T T |>.trans inf_le_left

private theorem derived_center_isCompl : IsCompl (derivedSeries ℚ E 1) (center ℚ E) := by
  let D := derivedSeries ℚ E 1
  obtain ⟨T, ht⟩ := hc D
  have hTT : ⁅T,T⁆ ≤ D ⊓ T :=
    le_inf (mono_lie (le_top (a := T)) (le_top (a := T))) ((lie_le_inf T T).trans inf_le_left)
  have hcen := abelian_ideal_central hc T (eq_bot_iff.mpr (hTT.trans ht.inf_eq_bot.le))
  exact ⟨(center_disjoint_derived hc).symm, ht.codisjoint.mono_right hcen⟩

variable [FiniteDimensional ℚ E]

-- Descend the radical's derived series. Each central derived term also lies in
-- the full derived ideal, so disjointness makes it zero.
private theorem radical_central_of_complements : radical ℚ E = center ℚ E := by
  apply le_antisymm _ (center_le_radical ℚ E)
  let R := radical ℚ E
  obtain ⟨m, hm⟩ := IsSolvable.solvable ℚ R
  have descend (k : ℕ) : derivedSeriesOfIdeal ℚ E k R ≤ center ℚ E → R ≤ center ℚ E := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      apply ih
      apply abelian_ideal_central hc
      rw [← derivedSeriesOfIdeal_succ]
      exact eq_bot_iff.mpr ((le_inf hk (derivedSeriesOfIdeal_le le_top (by omega : 1 ≤ k + 1))).trans
        (center_disjoint_derived hc).le_bot)
  apply descend m
  rw [(LieIdeal.derivedSeries_eq_bot_iff R m).mp hm]
  exact bot_le

private theorem derived_trivialRadical_of_complements :
    HasTrivialRadical ℚ (derivedSeries ℚ E 1) := by
  let D := derivedSeries ℚ E 1
  have hcD := derived_center_isCompl hc
  apply (hasTrivialRadical_iff_no_abelian_ideals _ _).mpr
  intro I hi
  let W : LieIdeal ℚ E :=
    { I.toSubmodule.map D.toSubmodule.subtype with
      lie_mem := by
        rintro x _ ⟨y, hy, rfl⟩
        have hx : x ∈ D ⊔ center ℚ E := by
          rw [show D ⊔ center ℚ E = ⊤ from hcD.sup_eq_top]
          trivial
        obtain ⟨d, hd, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
        have he : ⁅z,(y : E)⁆ = 0 := by rw [← lie_skew, hz (y : E), neg_zero]
        change ⁅d + z,(y : E)⁆ ∈ I.toSubmodule.map D.toSubmodule.subtype
        rw [add_lie, he, add_zero]
        exact ⟨⁅(⟨d,hd⟩ : D), y⁆, I.lie_mem hy, rfl⟩ }
  have hW : ⁅W,W⁆ = ⊥ := by
    apply (lie_eq_bot_iff _ _).mpr
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg (fun u : I => (u.val.val : E)) (hi.trivial ⟨a,ha⟩ ⟨b,hb⟩)
  have hz := abelian_ideal_central hc W hW
  apply eq_bot_iff.mpr
  intro x hx
  apply Subtype.ext
  exact hcD.disjoint.le_bot ⟨x.property, hz (show (x : E) ∈ W from ⟨x,hx,rfl⟩)⟩
end Complemented

/-- Proposition 2.2(2), rational reductivity and the real center and tangent-space clauses. -/
theorem cartan_reductivity {J₀ : Fin n → ℝ} (h : J ∈ domain L J₀ U.toSubmodule) :
    LieAlgebra.radical ℚ U = LieAlgebra.center ℚ U ∧
    LieAlgebra.HasTrivialRadical ℚ (LieAlgebra.derivedSeries ℚ U 1) ∧
    LieAlgebra.IsSemisimple ℚ (LieAlgebra.derivedSeries ℚ U 1) ∧
    IsCompl (LieAlgebra.derivedSeries ℚ U 1) (LieAlgebra.center ℚ U) ∧
    (∀ z ∈ LieAlgebra.center ℝ (realSpanLie U), z.val ∈ cartanK L J) ∧
    realSpan (idealCoords U (LieAlgebra.center ℚ U)) ≤ cartanK L J ∧
    realSpan U.toSubmodule ⊓ cartanP L J =
      realSpan (idealCoords U (LieAlgebra.derivedSeries ℚ U 1)) ⊓ cartanP L J := by
  have hc (I : LieIdeal ℚ U) : ∃ T, IsCompl I T := ⟨_, ideal_cartan_complement U h I⟩
  let _ := derived_trivialRadical_of_complements hc
  exact ⟨radical_central_of_complements hc, inferInstance, inferInstance, derived_center_isCompl hc,
    fun _ => real_center_in_k U h, realSpan_center_le_k U h, realSpan_derived_inf_p U h⟩

/-- The automorphism represented by the Cartan matrix is its own inverse. -/
def cartanLieEquiv (h : J ∈ periodPoints L) : Carrier L ℝ ≃ₗ⁅ℝ⁆ Carrier L ℝ := by
  let f : Carrier L ℝ →ₗ[ℝ] Carrier L ℝ := (cartanMatrix L J).mulVecLin
  have hi : Function.Involutive f := by
    intro x
    change Fin n → ℝ at x
    change cartanMatrix L J *ᵥ (cartanMatrix L J *ᵥ (x : Fin n → ℝ)) = (x : Fin n → ℝ)
    rw [mulVec_mulVec, cartanMatrix_involution h, one_mulVec]
  exact { (LinearEquiv.ofInvolutive f hi : Carrier L ℝ ≃ₗ[ℝ] Carrier L ℝ) with
    map_lie' := fun {x y} => cartanMatrix_map_bracket h x y }

@[simp] theorem cartanLieEquiv_apply (h : J ∈ periodPoints L) (x : Carrier L ℝ) :
    cartanLieEquiv h x = cartanMatrix L J *ᵥ x := rfl

/-- The complex structure on the noncompact summand. -/
def cartanComplex : Module.End ℝ (cartanP L J) :=
  (adjointMatrix L ℝ J).mulVecLin.restrict fun x hx => mem_cartanP.mpr <| by
    change (adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ ((adjointMatrix L ℝ J) *ᵥ x)) = -((adjointMatrix L ℝ J) *ᵥ x)
    rw [mem_cartanP.mp hx, mulVec_neg]

theorem cartanComplex_sq : (cartanComplex (L := L) (J := J)) ^ 2 = -1 := by
  ext x : 1
  exact Subtype.ext (mem_cartanP.mp x.property)

theorem cartan_stabilizer_commutes (g : Carrier L ℝ ≃ₗ⁅ℝ⁆ Carrier L ℝ)
    (hg : g (J : Carrier L ℝ) = J) (x : Carrier L ℝ) :
    g ((adjointMatrix L ℝ J) *ᵥ x : Carrier L ℝ) = (adjointMatrix L ℝ J) *ᵥ g x := by
  let j : Carrier L ℝ := J
  change g j = j at hg
  change g ⁅j,x⁆ = ⁅j,g x⁆
  rw [g.map_lie, hg]

/-- The compact summand is maximal even among linear subspaces on which the
ambient Killing quadratic form is nonpositive. -/
theorem cartanK_maximal_nonpositive (h : J ∈ periodPoints L)
    (W : Submodule ℝ (Fin n → ℝ)) (hk : cartanK L J ≤ W)
    (hw : ∀ x ∈ W, x ⬝ᵥ (killingMatrix L ℝ *ᵥ x) ≤ 0) : W = cartanK L J := by
  apply le_antisymm _ hk
  intro x hx
  have hs : x ∈ cartanK L J ⊔ cartanP L J := by
    rw [(cartan_isCompl h).sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
  have hbw : b ∈ W := by simpa using W.sub_mem hx (hk ha)
  have he : b = 0 := by
    by_contra hn
    exact (hw b hbw).not_gt (cartan_killing_positive h hb hn)
  simpa [he] using ha

/-- Proposition 2.2(1), the algebraic Cartan structure at every period point. -/
theorem cartan_structure (h : J ∈ periodPoints L) :
    (killingMatrix L ℚ).det ≠ 0 ∧ LieAlgebra.IsSemisimple ℚ (Carrier L ℚ) ∧
    LieAlgebra.IsSemisimple ℝ (Carrier L ℝ) ∧
    cartanMatrix L J * cartanMatrix L J = 1 ∧
    (∀ x y, cartanMatrix L J *ᵥ (adjointMatrix L ℝ x *ᵥ y) =
      adjointMatrix L ℝ (cartanMatrix L J *ᵥ x) *ᵥ (cartanMatrix L J *ᵥ y)) ∧
    IsCompl (cartanK L J) (cartanP L J) ∧
    (∀ x ∈ cartanK L J, x ≠ 0 → x ⬝ᵥ (killingMatrix L ℝ *ᵥ x) < 0) ∧
    (∀ x ∈ cartanP L J, x ≠ 0 → 0 < x ⬝ᵥ (killingMatrix L ℝ *ᵥ x)) :=
  ⟨killing_det_rat_ne_zero h, carrier_semisimple_of_det L ℚ (killing_det_rat_ne_zero h),
    carrier_semisimple_of_det L ℝ (killing_det_real_ne_zero h),
    cartanMatrix_involution h, cartanMatrix_map_bracket h, cartan_isCompl h,
    fun _ => cartan_killing_negative h, fun _ => cartan_killing_positive h⟩

end APZ.PureShimura
