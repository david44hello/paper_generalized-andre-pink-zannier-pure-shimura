/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! Arithmetic translates and finite-index descent of the frame-form zero loci. -/
@[expose] public section
noncomputable section
namespace APZ.PureShimura
open Matrix Complex
variable {n : ℕ} {L : LieLattice n} {J₀ J : Fin n → ℝ}
variable {Γ Γ' : Subgroup (GL (Fin n) ℤ)} {k l : ℕ}
variable {f h : FrameMatrix L J₀ → ℂ} {B : FrameMatrix L J₀}

/-- Integral arithmetic action matrix after extending scalars. -/
abbrev castGL (R : Type) [CommRing R] (g : GL (Fin n) ℤ) :=
  (Int.castRingHom R).mapMatrix g.val

private theorem castGL_mul (R : Type) [CommRing R] (g t : GL (Fin n) ℤ) :
    castGL R (g * t) = castGL R g * castGL R t := map_mul _ _ _

private theorem castGL_one (R : Type) [CommRing R] :
    castGL R (1 : GL (Fin n) ℤ) = 1 := map_one _

private theorem castGL_det_ne (g : GL (Fin n) ℤ) : (castGL ℂ g).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (g.isUnit.map (Int.castRingHom ℂ).mapMatrix)).ne_zero

private theorem action_comp (g t : GL (Fin n) ℤ) (x : Fin n → ℝ) :
    arithmeticAction g (arithmeticAction t x) = arithmeticAction (g * t) x := by
  change castGL ℝ g *ᵥ (castGL ℝ t *ᵥ x) = castGL ℝ (g*t) *ᵥ x
  rw [castGL_mul, Matrix.mulVec_mulVec]

private theorem action_id (x : Fin n → ℝ) : arithmeticAction 1 x = x := by
  change castGL ℝ 1 *ᵥ x = x
  rw [castGL_one, one_mulVec]

private lemma intMap (M : Matrix (Fin n) (Fin n) ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by ext; simp

private lemma aut_col {g : GL (Fin n) ℤ} (hg : IsAut L J₀ g) (i : Fin n) :
    g.val * L.c i = adjointMatrix L ℤ (g.val.col i) * g.val := by
  have e := hg.1 (Pi.single i 1)
  rw [mulVec_single_one] at e
  simpa [adjointMatrix, Pi.single_apply, ite_smul, intMap] using e

private lemma adjoint_cast_col (R : Type) [CommRing R] (g : GL (Fin n) ℤ) (i : Fin n) :
    (Int.castRingHom R).mapMatrix (adjointMatrix L ℤ (g.val.col i)) =
      adjointMatrix L R ((castGL R g).col i) := by
  ext a b
  simp only [adjointMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_id, Int.cast_sum, Int.cast_mul, Int.coe_castRingHom,
    Matrix.col_apply, castGL]

private lemma aut_adjoint_cast (R : Type) [CommRing R] {g : GL (Fin n) ℤ}
    (hg : IsAut L J₀ g) (x : Fin n → R) :
    castGL R g * adjointMatrix L R x = adjointMatrix L R (castGL R g *ᵥ x) * castGL R g := by
  have hcol (i : Fin n) :
      castGL R g * (L.c i).map (Int.cast : ℤ → R) =
        adjointMatrix L R ((castGL R g).col i) * castGL R g := by
    have hv := congrArg (Int.castRingHom R).mapMatrix (aut_col hg i)
    rw [map_mul, map_mul, adjoint_cast_col] at hv
    exact hv
  simp only [adjointMatrix, Finset.mul_sum, Matrix.mul_smul, hcol]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.sum_mul,
    Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.col_apply, mul_comm]

private lemma aut_killing_int {g : GL (Fin n) ℤ} (hg : IsAut L J₀ g) :
    g.valᵀ * killingMatrix L ℤ * g.val = killingMatrix L ℤ := by
  have hc (i : Fin n) : adjointMatrix L ℤ (g.val.col i) =
      g.val * L.c i * (↑g⁻¹ : Matrix _ _ ℤ) := by
    rw [aut_col hg, Matrix.mul_assoc, Units.mul_inv, mul_one]
  ext i j
  have ht : (adjointMatrix L ℤ (g.val.col i) * adjointMatrix L ℤ (g.val.col j)).trace =
      (L.c i * L.c j).trace := by
    rw [hc, hc]
    convert Matrix.trace_units_conj g (L.c i * L.c j) using 1
    simp [Matrix.mul_assoc]
  calc
    _ = (adjointMatrix L ℤ (g.val.col i) * adjointMatrix L ℤ (g.val.col j)).trace := by
      simp only [adjointMatrix, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        killingMatrix, Matrix.of_apply, Int.cast_id, Matrix.col_apply, intMap]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_comm, mul_left_comm]
    _ = _ := ht

theorem IsAut.killing_congruence {g : GL (Fin n) ℤ} (hg : IsAut L J₀ g) :
    (castGL ℂ g)ᴴ * killingMatrix L ℂ * castGL ℂ g = killingMatrix L ℂ := by
  have hK : (Int.castRingHom ℂ).mapMatrix (killingMatrix L ℤ) = killingMatrix L ℂ := by
    ext; simp [killingMatrix]
  have ht : (Int.castRingHom ℂ).mapMatrix g.valᵀ = (castGL ℂ g)ᴴ := by ext; simp [castGL]
  simpa only [map_mul, hK, ht] using congrArg (Int.castRingHom ℂ).mapMatrix (aut_killing_int hg)

theorem IsFrame.arithmetic {g : GL (Fin n) ℤ} (hg : IsAut L J₀ g) (hB : IsFrame L J₀ J B) :
    IsFrame L J₀ (arithmeticAction g J) (castGL ℂ g * Matrix.of B) := by
  refine ⟨hg.2 ▸ Set.mem_image_of_mem _ hB.1, ?_, ?_⟩
  · have hc := congrArg (algebraMap ℝ ℂ).mapMatrix (aut_adjoint_cast ℝ hg J)
    have hg' : (algebraMap ℝ ℂ).mapMatrix (castGL ℝ g) = castGL ℂ g := by ext; simp [castGL]
    simp only [map_mul, hg'] at hc
    change (algebraMap ℝ ℂ).mapMatrix (adjointMatrix L ℝ (castGL ℝ g *ᵥ J)) *
      (castGL ℂ g * Matrix.of B) = I • (castGL ℂ g * Matrix.of B)
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
    change castGL ℂ g * ((adjointMatrix L ℝ J).map ofReal * Matrix.of B) = _
    rw [hB.2.1, Matrix.mul_smul]
  · exact (Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (castGL_det_ne g)).trans hB.2.2

theorem IsForm.restrictSubgroup (hf : IsForm L J₀ Γ k f) (hle : Γ' ≤ Γ) :
    IsForm L J₀ Γ' k f := { hf with inv := fun g hg => hf.inv g (hle hg) }

theorem Closed.restrictSubgroup {W : Set (Fin n → ℝ)} (hW : Closed L J₀ Γ W) (hle : Γ' ≤ Γ) :
    Closed L J₀ Γ' W := by
  obtain ⟨T, hT, he⟩ := hW
  refine ⟨T, fun f hf => ?_, he⟩
  obtain ⟨k, hk⟩ := hT f hf
  exact ⟨k, hk.restrictSubgroup hle⟩

/-- Pullback along an automorphism preserves the analytic, weight, and bound conditions.
The subgroup condition describes when the pullback has the requested invariance. -/
theorem IsForm.pullback {g : GL (Fin n) ℤ} (hg : IsAut L J₀ g)
    (hf : IsForm L J₀ Γ k f) (hconj : ∀ t ∈ Γ', g * t * g⁻¹ ∈ Γ) :
    IsForm L J₀ Γ' k (fun B => f (castGL ℂ g * Matrix.of B)) := by
  let T : FrameMatrix L J₀ →ₗ[ℂ] FrameMatrix L J₀ := {
    toFun := fun B => castGL ℂ g * Matrix.of B
    map_add' := fun X Y => Matrix.mul_add _ _ _
    map_smul' := by
      intro c X
      change castGL ℂ g * (c • Matrix.of X) = c • (castGL ℂ g * Matrix.of X)
      exact Matrix.mul_smul (castGL ℂ g) c (Matrix.of X) }
  have hT := T.toContinuousLinearMap.analyticOnNhd {B | ∃ J, IsFrame L J₀ J B}
  refine ⟨hf.holo.comp hT.analyticOn ?_, ?_, ?_, ?_⟩
  · rintro B ⟨J, hB⟩
    exact ⟨_, hB.arithmetic hg⟩
  · intro J B hB a ha
    change f (castGL ℂ g * (Matrix.of B * a)) * a.det ^ k = _
    rw [← Matrix.mul_assoc]
    exact hf.wt _ _ (hB.arithmetic hg) a ha
  · intro t ht J B hB
    have hi := hf.inv _ (hconj t ht) _ _ (hB.arithmetic hg)
    change f (castGL ℂ (g * t * g⁻¹) * (castGL ℂ g * Matrix.of B)) = _ at hi
    rw [← Matrix.mul_assoc, ← castGL_mul, inv_mul_cancel_right] at hi
    change f (castGL ℂ g * (castGL ℂ t * Matrix.of B)) = _
    rwa [← Matrix.mul_assoc, ← castGL_mul]
  · obtain ⟨C, hC⟩ := hf.bdd
    refine ⟨C, fun J B hB => ?_⟩
    have hb := hC _ _ (hB.arithmetic hg)
    have he : (castGL ℂ g * Matrix.of B)ᴴ * killingMatrix L ℂ * (castGL ℂ g * Matrix.of B) =
        (Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B := by
      rw [Matrix.conjTranspose_mul]
      calc
        _ = (Matrix.of B)ᴴ * ((castGL ℂ g)ᴴ * killingMatrix L ℂ * castGL ℂ g) * Matrix.of B := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hg.killing_congruence]
    change ‖f _‖ ^ 2 * ‖((castGL ℂ g * Matrix.of B)ᴴ * _ * (castGL ℂ g * Matrix.of B)).det‖ ^ k ≤ C at hb
    rwa [he] at hb

theorem IsForm.zero_form (k : ℕ) : IsForm L J₀ Γ k (fun _ => 0) :=
  ⟨analyticOn_const, by simp, by simp, ⟨0, by simp⟩⟩

theorem IsForm.one_form : IsForm L J₀ Γ 0 (fun _ => 1) :=
  ⟨analyticOn_const, by simp, by simp, ⟨1, by simp⟩⟩

theorem IsForm.add (hf : IsForm L J₀ Γ k f) (hh : IsForm L J₀ Γ k h) :
    IsForm L J₀ Γ k (fun B => f B + h B) := by
  refine ⟨hf.holo.add hh.holo, ?_, ?_, ?_⟩
  · intro J B hB a ha; rw [add_mul, hf.wt _ _ hB _ ha, hh.wt _ _ hB _ ha]
  · intro t ht J B hB; rw [hf.inv _ ht _ _ hB, hh.inv _ ht _ _ hB]
  · obtain ⟨C, hC⟩ := hf.bdd
    obtain ⟨D, hD⟩ := hh.bdd
    refine ⟨2 * (C + D), fun J B hB => ?_⟩
    have hn : ‖f B + h B‖ ^ 2 ≤ 2 * (‖f B‖ ^ 2 + ‖h B‖ ^ 2) := calc
      _ ≤ (‖f B‖ + ‖h B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ _ := by nlinarith [sq_nonneg (‖f B‖ - ‖h B‖)]
    have hr := mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg
      ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det) k)
    linarith only [hr, hC J B hB, hD J B hB]

theorem IsForm.mul (hf : IsForm L J₀ Γ k f) (hh : IsForm L J₀ Γ l h) :
    IsForm L J₀ Γ (k+l) (fun B => f B * h B) := by
  refine ⟨hf.holo.mul hh.holo, ?_, ?_, ?_⟩
  · intro J B hB a ha
    rw [pow_add, ← hf.wt _ _ hB a ha, ← hh.wt _ _ hB a ha]
    ring
  · intro t ht J B hB; rw [hf.inv _ ht _ _ hB, hh.inv _ ht _ _ hB]
  · obtain ⟨C, hC⟩ := hf.bdd
    obtain ⟨D, hD⟩ := hh.bdd
    refine ⟨C * D, fun J B hB => ?_⟩
    have hn : 0 ≤ ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k := by positivity
    have he := mul_le_mul (hC J B hB) (hD J B hB) (by positivity) (hn.trans (hC J B hB))
    rw [norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
    exact he

theorem Closed.mapsTo_arithmetic {W : Set (Fin n → ℝ)} (hW : Closed L J₀ Γ W)
    (ha : ∀ g ∈ Γ, IsAut L J₀ g) {g : GL (Fin n) ℤ} (hg : g ∈ Γ) :
    Set.MapsTo (arithmeticAction g) W W := by
  obtain ⟨T, hT, rfl⟩ := hW
  rintro J ⟨hJ, hz⟩
  refine ⟨(ha g hg).2 ▸ Set.mem_image_of_mem _ hJ, ?_⟩
  intro f hf B hB
  obtain ⟨k, hk⟩ := hT f hf
  have hB' := hB.arithmetic (ha _ (Γ.inv_mem hg))
  rw [action_comp, inv_mul_cancel, action_id] at hB'
  have hh := hk.inv g hg J _ hB'
  change f (castGL ℂ g * (castGL ℂ g⁻¹ * Matrix.of B)) = _ at hh
  rw [← Matrix.mul_assoc, ← castGL_mul, mul_inv_cancel, castGL_one, Matrix.one_mul] at hh
  exact hh.trans (hz f hf _ hB')

theorem forms_sum {ι : Type*} (s : Finset ι) (a : ι → FrameMatrix L J₀ → ℂ)
    (ha : ∀ i ∈ s, IsForm L J₀ Γ k (a i)) :
    IsForm L J₀ Γ k (fun B => ∑ i ∈ s, a i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsForm.zero_form (L := L) (J₀ := J₀) (Γ := Γ) k)
  | insert i s hi ih =>
    simpa [Finset.sum_insert, hi] using
      (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

private theorem forms_prod {ι : Type*} (s : Finset ι) (a : ι → FrameMatrix L J₀ → ℂ)
    (ha : ∀ i ∈ s, IsForm L J₀ Γ k (a i)) :
    IsForm L J₀ Γ (k * s.card) (fun B => ∏ i ∈ s, a i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsForm.one_form (L := L) (J₀ := J₀) (Γ := Γ))
  | insert i s hi ih =>
    simpa [Finset.card_insert_of_notMem hi, Nat.mul_add, Nat.add_comm, Finset.prod_insert, hi] using
      (ha i (Finset.mem_insert_self _ _)).mul (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

private abbrev Cosets (Γ' Γ : Subgroup (GL (Fin n) ℤ)) := Γ ⧸ Γ'.subgroupOf Γ
private def cosetForm (Γ' Γ : Subgroup (GL (Fin n) ℤ)) (q : Cosets Γ' Γ)
    (f : FrameMatrix L J₀ → ℂ) (B : FrameMatrix L J₀) :=
  f (castGL ℂ (↑q.out : GL (Fin n) ℤ)⁻¹ * Matrix.of B)

private theorem cosetForm_mk (hf : IsForm L J₀ Γ' k f) (ha : ∀ g ∈ Γ, IsAut L J₀ g)
    (g : Γ) (hB : IsFrame L J₀ J B) :
    cosetForm Γ' Γ (QuotientGroup.mk g) f B = f (castGL ℂ (↑g : GL (Fin n) ℤ)⁻¹ * Matrix.of B) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (s := Γ'.subgroupOf Γ) g
  unfold cosetForm
  rw [hu]
  have hu' : (↑(u : Γ) : GL (Fin n) ℤ) ∈ Γ' := u.2
  change f (castGL ℂ ((↑g : GL (Fin n) ℤ) * ((u : Γ) : GL (Fin n) ℤ))⁻¹ * Matrix.of B) = _
  rw [_root_.mul_inv_rev, castGL_mul, Matrix.mul_assoc]
  exact hf.inv _ (Γ'.inv_mem hu') _ _ (hB.arithmetic (ha _ (Γ.inv_mem g.2)))

private theorem cosetForm_perm (hf : IsForm L J₀ Γ' k f) (ha : ∀ g ∈ Γ, IsAut L J₀ g)
    (t : Γ) (q : Cosets Γ' Γ) (hB : IsFrame L J₀ J B) :
    cosetForm Γ' Γ q f (castGL ℂ t * Matrix.of B) = cosetForm Γ' Γ (t⁻¹ • q) f B := by
  induction q using Quotient.inductionOn' with
  | _ g =>
    change cosetForm Γ' Γ (QuotientGroup.mk g) f _ =
      cosetForm Γ' Γ (QuotientGroup.mk (t⁻¹ * g)) f _
    refine (cosetForm_mk hf ha g (hB.arithmetic (ha t t.2))).trans (Eq.trans ?_ (cosetForm_mk hf ha (t⁻¹ * g) hB).symm)
    change f (castGL ℂ (↑g : GL (Fin n) ℤ)⁻¹ * (castGL ℂ t * Matrix.of B)) =
      f (castGL ℂ ((↑t : GL (Fin n) ℤ)⁻¹ * (g : GL (Fin n) ℤ))⁻¹ * Matrix.of B)
    rw [_root_.mul_inv_rev, inv_inv, castGL_mul, Matrix.mul_assoc]
    rfl

private def symmetricForm {ι : Type*} [Fintype ι] (r : ℕ)
    (a : ι → FrameMatrix L J₀ → ℂ) (B : FrameMatrix L J₀) : ℂ :=
  ∑ s ∈ Finset.univ.powersetCard r, ∏ i ∈ s, a i B

private theorem symmetricForm_isForm [Fintype (Cosets Γ' Γ)]
    (hf : IsForm L J₀ Γ' k f) (ha : ∀ g ∈ Γ, IsAut L J₀ g) (r : ℕ) :
    IsForm L J₀ Γ (k*r) (symmetricForm r (fun q => cosetForm Γ' Γ q f)) := by
  classical
  let a (q : Cosets Γ' Γ) := cosetForm Γ' Γ q f
  have hbot (q) : IsForm L J₀ ⊥ k (a q) := by
    apply hf.pullback (ha _ (Γ.inv_mem q.out.2))
    intro t ht
    have he : t = 1 := ht
    simp [he]
  have he : IsForm L J₀ ⊥ (k*r) (symmetricForm r a) := by
    apply forms_sum
    intro s hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    rw [← hcard]
    exact forms_prod s a (fun i _ => hbot i)
  refine {he with inv := ?_}
  intro t ht J B hB
  let e : Equiv.Perm (Cosets Γ' Γ) := MulAction.toPerm (⟨t, ht⟩ : Γ)⁻¹
  unfold symmetricForm
  rw [← Finset.esymm_map_val, ← Finset.esymm_map_val]
  congr 1
  calc
    _ = Finset.univ.val.map ((fun q => a q B) ∘ e) := by
      apply Multiset.map_congr rfl
      intro q _
      exact cosetForm_perm hf ha ⟨t, ht⟩ q hB
    _ = _ := by rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

private theorem symmetricForm_separates {ι : Type*} [Fintype ι]
    (a : ι → FrameMatrix L J₀ → ℂ) (h : ∃ i, a i B ≠ 0) :
    ∃ r > 0, r ≤ Fintype.card ι ∧ symmetricForm r a B ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i => a i B ≠ 0)
  obtain ⟨i, hi⟩ := h
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨S.card, hS.card_pos, S.card_le_univ, ?_⟩
  unfold symmetricForm
  rw [Finset.sum_eq_single S]
  · exact Finset.prod_ne_zero_iff.mpr fun j hj => (Finset.mem_filter.mp hj).2
  · intro t ht hne
    have hn : ¬ t ⊆ S := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub
      (Finset.mem_powersetCard.mp ht).2.ge)
    obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hn
    exact Finset.prod_eq_zero hj (by simpa [S] using hj')
  · simp

/-- A separating form of weight k for the subgroup gives a separating form of
weight k*r for the larger group, with r bounded by the relative index. -/
theorem IsForm.exists_descended_separator [Γ'.IsFiniteRelIndex Γ] (hf : IsForm L J₀ Γ' k f)
    (ha : ∀ g ∈ Γ, IsAut L J₀ g) {W : Set (Fin n → ℝ)}
    (hstable : ∀ g ∈ Γ, Set.MapsTo (arithmeticAction g) W W)
    (hz : ∀ x ∈ W, ∀ C, IsFrame L J₀ x C → f C = 0)
    (hB : IsFrame L J₀ J B) (hne : f B ≠ 0) :
    ∃ r, 0 < r ∧ r ≤ Γ'.relIndex Γ ∧ ∃ u, IsForm L J₀ Γ (k*r) u ∧ u B ≠ 0 ∧
      ∀ x ∈ W, ∀ C, IsFrame L J₀ x C → u C = 0 := by
  classical
  let _ : Fintype (Cosets Γ' Γ) := Fintype.ofFinite _
  let a (q : Cosets Γ' Γ) := cosetForm Γ' Γ q f
  have hnz : a (QuotientGroup.mk 1) B ≠ 0 := by
    change cosetForm Γ' Γ (QuotientGroup.mk (1 : Γ)) f B ≠ 0
    rw [cosetForm_mk hf ha _ hB, Subgroup.coe_one, inv_one, castGL_one, Matrix.one_mul]
    exact hne
  obtain ⟨r, hr, hle, hsep⟩ := symmetricForm_separates a ⟨_, hnz⟩
  refine ⟨r, hr, ?_, symmetricForm r a, symmetricForm_isForm hf ha r, hsep, ?_⟩
  · change r ≤ Nat.card (Cosets Γ' Γ)
    rwa [Nat.card_eq_fintype_card]
  · intro x hx C hC
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨q, hq⟩ := Finset.card_pos.mp ((Finset.mem_powersetCard.mp hs).2.symm ▸ hr)
    apply Finset.prod_eq_zero hq
    exact hz _ (hstable _ (Γ.inv_mem q.out.2) hx) _ (hC.arithmetic (ha _ (Γ.inv_mem q.out.2)))

/-- Proposition 2.5(1) for frame-form closed sets. The elementary symmetric
functions of the coset translates descend directly from the permutation action. -/
theorem closed_iff_invariant_and_subgroupClosed (hle : Γ' ≤ Γ)
    (ha : ∀ g ∈ Γ, IsAut L J₀ g) [Γ'.IsFiniteRelIndex Γ] (W : Set (Fin n → ℝ)) :
    Closed L J₀ Γ W ↔
      (∀ g ∈ Γ, Set.MapsTo (arithmeticAction g) W W) ∧ Closed L J₀ Γ' W := by
  classical
  constructor
  · intro h
    exact ⟨fun _ hg => h.mapsTo_arithmetic ha hg, h.restrictSubgroup hle⟩
  rintro ⟨hstable, T, hT, hW⟩
  let U := {u : FrameMatrix L J₀ → ℂ | (∃ w, IsForm L J₀ Γ w u) ∧
    ∀ J ∈ W, ∀ B, IsFrame L J₀ J B → u B = 0}
  refine ⟨U, fun _ hu => hu.1, Set.ext fun J => ⟨?_, ?_⟩⟩
  · intro hj
    exact ⟨(hW ▸ hj).1, fun u hu B hB => hu.2 J hj B hB⟩
  · rintro ⟨hj, hvan⟩
    by_contra hn
    have hn' : ¬ ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0 :=
      fun hall => hn (hW ▸ ⟨hj, hall⟩)
    push Not at hn'
    obtain ⟨f, hfT, B, hB, hne⟩ := hn'
    obtain ⟨k, hf⟩ := hT f hfT
    obtain ⟨r, _, _, u, hu, hne', hz⟩ := hf.exists_descended_separator ha hstable
      (fun x hx C hC => (hW ▸ hx).2 f hfT C hC) hB hne
    exact hne' (hvan u ⟨⟨k*r, hu⟩, hz⟩ B hB)

end APZ.PureShimura
