/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Eigenframes
public import APZ.LieBridge
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Direct products, finite-index counting and principal levels
Direct-sum identities and index bounds for the lattice and congruence definitions in Appendix A.
-/

@[expose] public section
noncomputable section
namespace APZ.ProductIndex
open PureShimura PureShimuraBounds Matrix
open scoped Pointwise

variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)

private theorem action_one (x : Fin n → ℝ) : arithmeticAction 1 x = x := by
  change ((Int.castRingHom ℝ).mapMatrix (1 : Matrix _ _ ℤ)) *ᵥ x = _
  simp

private theorem action_mul (a b : GL (Fin n) ℤ) (x : Fin n → ℝ) :
    arithmeticAction (a*b) x = arithmeticAction a (arithmeticAction b x) := by
  change ((Int.castRingHom ℝ).mapMatrix (a.val * b.val)) *ᵥ x = _
  rw [map_mul, ← mulVec_mulVec]
  rfl

/-- The actual Appendix A automorphisms form a subgroup, even for an arbitrary base point. -/
def autGroup : Subgroup (GL (Fin n) ℤ) where
  carrier := {g | IsAut L J g}
  one_mem' := ⟨by simp, by simp [show arithmeticAction (1 : GL (Fin n) ℤ) = id from
    funext action_one]⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x => ?_, ?_⟩
    · change (a.val*b.val)*_ = _*(a.val*b.val)
      rw [mul_assoc, hb.1 x, ← mul_assoc, ha.1, mul_assoc, mulVec_mulVec]
      rfl
    · change arithmeticAction (a*b) '' _ = _
      rw [show arithmeticAction (a*b) = arithmeticAction a ∘ arithmeticAction b from
        funext (action_mul a b), Set.image_comp, hb.2, ha.2]
  inv_mem' := by
    intro a ha
    refine ⟨fun x => ?_, ?_⟩
    · have h := ha.1 (a⁻¹.val *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
      have h' := congrArg (fun B => a⁻¹.val * B * a⁻¹.val) h
      simpa [← mul_assoc, mul_assoc] using h'.symm
    · calc
        arithmeticAction a⁻¹ '' hermitianDomain L J =
            arithmeticAction a⁻¹ '' (arithmeticAction a '' hermitianDomain L J) :=
              congrArg _ ha.2.symm
        _ = _ := by
          rw [← Set.image_comp, show arithmeticAction a⁻¹ ∘ arithmeticAction a = id from
            funext fun x => by rw [Function.comp_apply, ← action_mul, inv_mul_cancel, action_one]; rfl]
          simp

variable (M : ℕ)

/-- Reduction of integer invertible matrices, including modulus zero. -/
def reduction {ι : Type*} [Fintype ι] [DecidableEq ι] :
    GL ι ℤ →* GL ι (ZMod M) :=
  Units.map (Int.castRingHom (ZMod M)).mapMatrix.toMonoidHom

theorem reduction_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι ℤ) :
    reduction M g = 1 ↔ ∀ i j, (M : ℤ) ∣ (g.val - 1) i j := by
  have h : reduction M g = 1 ↔
      (Int.castRingHom (ZMod M)).mapMatrix (g.val - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact Units.ext_iff
  rw [h, ← Matrix.ext_iff]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem congruenceSubgroup_eq_inf_ker :
    congruenceSubgroup L J M = autGroup L J ⊓ (reduction M).ker := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    exact fun g hg => ⟨hg.1, (reduction_eq_one_iff M g).2 hg.2⟩
  · intro g hg
    exact Subgroup.subset_closure ⟨hg.1, (reduction_eq_one_iff M g).1 hg.2⟩

theorem mem_congruenceSubgroup_iff (g : GL (Fin n) ℤ) :
    g ∈ congruenceSubgroup L J M ↔ IsAut L J g ∧ ∀ i j, (M : ℤ) ∣ (g.val - 1) i j := by
  rw [congruenceSubgroup_eq_inf_ker]
  exact and_congr_right fun _ => reduction_eq_one_iff M g

/-- Refining each representative by the image of the old subgroup modulo M
gives a cover with at most one representative per attained residue matrix. -/
theorem index_inter_congruence {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ}
    (h : Index L J Γ s) [NeZero M] :
    Index L J (Γ ⊓ congruenceSubgroup L J M) (s * M ^ (n^2)) := by
  classical
  obtain ⟨hΓ, T, hT, cover⟩ := h
  let f := (reduction M).comp Γ.subtype
  let rep (z : f.range) : Γ := Classical.choose z.property
  have hrep (z : f.range) : f (rep z) = z.val := Classical.choose_spec z.property
  let S := (Finset.univ : Finset f.range).image fun z => (rep z).val
  refine ⟨fun g hg => hΓ g hg.1, T * S, ?_, ?_⟩
  · apply Finset.card_mul_le.trans
    apply Nat.mul_le_mul hT
    calc
      S.card ≤ Fintype.card f.range := Finset.card_image_le.trans_eq Finset.card_univ
      _ ≤ Fintype.card (Matrix (Fin n) (Fin n) (ZMod M)) :=
        Fintype.card_le_of_injective (fun z : f.range => z.val.val)
          (Units.val_injective.comp Subtype.val_injective)
      _ = _ := by rw [← Nat.card_eq_fintype_card]
                  simp [Matrix, ← pow_mul, sq]
  · intro g hg
    obtain ⟨t, ht, hk⟩ := cover g hg
    let k : Γ := ⟨t⁻¹*g, hk⟩
    let z := f.rangeRestrict k
    let b := rep z
    have hb : (b⁻¹*k).val ∈ congruenceSubgroup L J M := by
      rw [congruenceSubgroup_eq_inf_ker]
      refine ⟨hΓ _ (b⁻¹*k).property, ?_⟩
      change f (b⁻¹*k) = 1
      rw [map_mul, map_inv, hrep z]
      exact inv_mul_cancel _
    refine ⟨t*b.val, Finset.mul_mem_mul ht (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩), ?_⟩
    have he : (t*b.val)⁻¹*g = (b⁻¹*k).val := by simp [k, mul_assoc]
    rw [he]
    exact ⟨(b⁻¹*k).property, hb⟩

/-- The exact single-factor parameter s' used in (1.2) and Lemma 3.3(1). -/
theorem index_level_three {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ}
    (hs : Small L s) (h : Index L J Γ s) :
    Index L J (Γ ⊓ congruenceSubgroup L J 3) (max s (s * 3 ^ (s^2))) := by
  obtain ⟨ha, T, hT, ht⟩ := index_inter_congruence L J 3 h
  exact ⟨ha, T, hT.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left hs.1 2))).trans (le_max_right ..)), ht⟩

/-- Orbit-stabilizer counts same-sized subsets, keeping the binomial bound. -/
theorem index_finset_stabilizer_le_choose {G α : Type*} [Group G] [Fintype α] [DecidableEq α]
    [MulAction G α] (S : Finset α) :
    (MulAction.stabilizer G S).index ≤ (Fintype.card α).choose S.card := by
  classical
  rw [Subgroup.index_eq_card, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G S),
    ← Fintype.card_finset_len]
  let incl (x : MulAction.orbit G S) : {t : Finset α // t.card = S.card} :=
    ⟨x.val, by obtain ⟨g, hg⟩ := x.property; rw [← hg, Finset.card_smul_finset]⟩
  exact (Nat.card_le_card_of_injective incl (fun x y h =>
    Subtype.ext (congrArg (fun z : {t : Finset α // t.card = S.card} => z.val) h))).trans_eq Nat.card_eq_fintype_card

/-- Rational extension of the adjoint intertwining equation from Appendix A. -/
theorem rat_adjoint_intertwines (g : autGroup L J) (x : Fin n → ℚ) :
    g.val.val.map (Int.cast : ℤ → ℚ) * adjointMatrix L ℚ x =
    adjointMatrix L ℚ (g.val.val.map (Int.cast : ℤ → ℚ) *ᵥ x) * g.val.val.map Int.cast := by
  let f := Int.castRingHom ℚ
  let A := f.mapMatrix g.val.val
  have hcast (z : Fin n → ℤ) : f.mapMatrix (adjointMatrix L ℤ z) =
      adjointMatrix L ℚ (fun i => (z i : ℚ)) := by
    ext i j
    change ((adjointMatrix L ℤ z i j : ℤ) : ℚ) = _
    simp only [adjointMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      Int.cast_sum, Int.cast_mul, Int.cast_id]
  have hcol (i : Fin n) : A * (L.c i).map Int.cast =
      adjointMatrix L ℚ (A.col i) * A := by
    have h := congrArg f.mapMatrix (g.property.1 (Pi.single i 1))
    rw [map_mul, map_mul, hcast, hcast, mulVec_single_one] at h
    simpa [adjointMatrix, Pi.single_apply, ite_smul, A, f, Matrix.col_apply] using h
  have hv : A *ᵥ x = ∑ i, x i • A.col i := by
    funext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  change _ = adjointLinear L ℚ (A *ᵥ x) * A
  rw [hv, map_sum]
  simp only [map_smul, Finset.sum_mul, Matrix.smul_mul]
  change A * (∑ i, x i • (L.c i).map Int.cast) = _
  simp only [Finset.mul_sum, Matrix.mul_smul, hcol]
  rfl

/-- Every actual integral domain-preserving automorphism acts as a rational Lie equivalence. -/
def autToRatLieEquiv (g : autGroup L J) : Carrier L ℚ ≃ₗ⁅ℚ⁆ Carrier L ℚ where
  __ := (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) g.val)).toLinearEquiv
  map_lie' := by
    intro x y
    change Fin n → ℚ at x y
    let A := g.val.val.map (Int.cast : ℤ → ℚ)
    change A *ᵥ (adjointMatrix L ℚ x *ᵥ y) = adjointMatrix L ℚ (A *ᵥ x) *ᵥ (A *ᵥ y)
    simp only [mulVec_mulVec, A, rat_adjoint_intertwines L J g x]

@[simp] theorem autToRatLieEquiv_apply (g : autGroup L J) (x : Carrier L ℚ) :
    autToRatLieEquiv L J g x = g.val.val.map (Int.cast : ℤ → ℚ) *ᵥ x := rfl

theorem autToRatLieEquiv_one : autToRatLieEquiv L J 1 = LieEquiv.refl := by
  ext x : 1
  change Fin n → ℚ at x
  change (Int.castRingHom ℚ).mapMatrix (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ x = x
  simp

theorem autToRatLieEquiv_mul (g h : autGroup L J) :
    autToRatLieEquiv L J (g*h) = (autToRatLieEquiv L J h).trans (autToRatLieEquiv L J g) := by
  ext x : 1
  change Fin n → ℚ at x
  change (Int.castRingHom ℚ).mapMatrix (g.val.val*h.val.val) *ᵥ x = _
  rw [map_mul, ← mulVec_mulVec]
  rfl

section DirectSum
variable {m N : ℕ} {d : Fin m → ℕ}
abbrev BlockCoord {k : ℕ} (r : Fin k → ℕ) := Σ a : Fin k, Fin (r a)
variable (e : BlockCoord d ≃ Fin N) (F : ∀ a, LieLattice (d a))

/-- Block diagonal matrices in the chosen enumeration of all coordinates. -/
def blocks (R : Type*) [CommRing R] :
    (∀ a, Matrix (Fin (d a)) (Fin (d a)) R) →+* Matrix (Fin N) (Fin N) R :=
  (reindexRingEquiv R e).toRingHom.comp (blockDiagonal'RingHom (fun a => Fin (d a)) R)

@[simp] theorem blocks_same {R : Type*} [CommRing R] (B) (a : Fin m) (i j : Fin (d a)) :
    blocks e R B (e ⟨a,i⟩) (e ⟨a,j⟩) = B a i j := by
  change blockDiagonal' B (e.symm (e _)) (e.symm (e _)) = _
  simp

@[simp] theorem blocks_other {R : Type*} [CommRing R] (B) {a b : Fin m} (h : a ≠ b)
    (i : Fin (d a)) (j : Fin (d b)) :
    blocks e R B (e ⟨a,i⟩) (e ⟨b,j⟩) = 0 := by
  change blockDiagonal' B (e.symm (e _)) (e.symm (e _)) = _
  simp [blockDiagonal'_apply_ne, h]

def coeffBlocks (u : BlockCoord d) : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℤ :=
  Pi.single u.1 ((F u.1).c u.2)

def directC (u : Fin N) := blocks e ℤ (coeffBlocks F (e.symm u))

private theorem directC_at (a : Fin m) (i : Fin (d a)) :
    directC e F (e ⟨a,i⟩) = blocks e ℤ (Pi.single a ((F a).c i)) := by
  unfold directC
  rw [Equiv.symm_apply_apply]
  rfl

private theorem directC_sum (v : Fin N → ℤ) :
    (∑ k, v k • directC e F k) =
      blocks e ℤ (fun a => ∑ j, v (e ⟨a,j⟩) • (F a).c j) := by
  calc
    _ = ∑ u : BlockCoord d, v (e u) • directC e F (e u) := (e.sum_comp _).symm
    _ = blocks e ℤ (∑ u : BlockCoord d, v (e u) • coeffBlocks F u) := by
      simp [directC, map_sum]
    _ = _ := by
      congr 1
      funext a
      rw [Finset.sum_apply, Fintype.sum_sigma]
      rw [Finset.sum_eq_single a]
      · simp [coeffBlocks]
      · intro b _ hba
        simp [coeffBlocks, Pi.single_eq_of_ne hba.symm]
      · simp

theorem directSum_alt (i j k : Fin N) :
    directC e F i k j = -directC e F j k i := by
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨c,k⟩,rfl⟩ := e.surjective k
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      simpa [directC_at] using (F a).alt i j k
    · simp [directC_at, Ne.symm hac]
  · by_cases hbc : b = c
    · subst c
      simp [directC_at, Ne.symm hab]
    · by_cases hac : a = c
      · subst c
        simp [directC_at, hab]
      · simp [directC_at, Ne.symm hbc, Ne.symm hac]

theorem directSum_jac (i j : Fin N) :
    directC e F i * directC e F j - directC e F j * directC e F i =
      ∑ k, directC e F i k j • directC e F k := by
  rw [directC_sum]
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  simp only [directC_at, ← map_mul, ← map_sub]
  congr 1
  funext c
  by_cases hbc : b = c
  · subst c
    by_cases hab : a = b
    · subst b
      simp [(F a).jac]
    · simp [Pi.single_eq_of_ne (Ne.symm hab)]
  · simp [Ne.symm hbc]

/-- The m-ary block direct sum as an Appendix A integer Lie lattice. -/
def directSum : LieLattice N where
  c := directC e F
  alt := directSum_alt e F
  jac := directSum_jac e F

/-- The printed maximum controls both the total rank and every structure constant. -/
theorem directSum_small {s : Fin m → ℕ} (hs : ∀ a, Small (F a) (s a)) :
    Small (directSum e F) (max N (Finset.univ.sup s)) := by
  refine ⟨le_max_left .., ?_⟩
  intro i j k
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨c,k⟩,rfl⟩ := e.surjective k
  change |directC e F _ _ _| ≤ _
  by_cases hbc : b = c
  · subst c
    by_cases hab : a = b
    · subst b
      simp only [directC_at, blocks_same, Pi.single_eq_same]
      exact (hs a).2 i j k |>.trans (by exact_mod_cast
        (Finset.le_sup (f := s) (Finset.mem_univ a)).trans (le_max_right N _))
    · simp [directC_at, Pi.single_eq_of_ne (Ne.symm hab)]
  · simp [directC_at, blocks_other e _ hbc]

private theorem sum_coords {A : Type*} [AddCommMonoid A] (f : Fin N → A) :
    ∑ i, f i = ∑ a, ∑ j, f (e ⟨a,j⟩) := by
  rw [← e.sum_comp f, Fintype.sum_sigma]

/-- Projection of a vector to one of its original coordinate blocks. -/
def part {R : Type*} (x : Fin N → R) (a : Fin m) : Fin (d a) → R :=
  fun i => x (e ⟨a,i⟩)

theorem blocks_mulVec {R : Type*} [CommRing R] (B) (x : Fin N → R) (a : Fin m) :
    part e (blocks e R B *ᵥ x) a = B a *ᵥ part e x a := by
  funext i
  change (∑ j, blocks e R B (e ⟨a,i⟩) j * x j) = _
  rw [sum_coords e, Finset.sum_eq_single a]
  · simp [mulVec, dotProduct, part]
  · intro b _ h
    simp [h.symm]
  · simp

theorem blocks_injective {R : Type*} [CommRing R] : Function.Injective (blocks e R) := by
  intro A B h
  funext a
  ext i j
  simpa using congrArg (fun T : Matrix (Fin N) (Fin N) R => T (e ⟨a,i⟩) (e ⟨a,j⟩)) h

theorem adjointMatrix_directSum (R : Type) [CommRing R] (x : Fin N → R) :
    adjointMatrix (directSum e F) R x =
      blocks e R (fun a => adjointMatrix (F a) R (part e x a)) := by
  ext i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  simp only [adjointMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
  rw [sum_coords e]
  change (∑ u, ∑ k, x (e ⟨u,k⟩) * ((directC e F (e ⟨u,k⟩) _ _ : ℤ) : R)) = _
  by_cases hab : a = b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp [directC_at, Matrix.sum_apply, part]
    · intro b _ h
      simp [directC_at, Pi.single_eq_of_ne h.symm]
    · simp
  · simp [directC_at, hab]

theorem trace_blocks {R : Type*} [CommRing R] (B) :
    (blocks e R B).trace = ∑ a, (B a).trace := by
  unfold Matrix.trace
  rw [sum_coords e]
  simp [Matrix.diag]

theorem killingMatrix_directSum (R : Type) [CommRing R] :
    killingMatrix (directSum e F) R = blocks e R (fun a => killingMatrix (F a) R) := by
  ext i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  change (((directC e F _ * directC e F _).trace : ℤ) : R) = _
  rw [directC_at, directC_at, ← map_mul, trace_blocks, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst b
      simp [killingMatrix]
    · simp [hab]
  · intro c _ hca
    simp [Pi.single_eq_of_ne hca]
  · simp

theorem blocks_posDef_iff (B : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℝ) :
    (blocks e ℝ B).PosDef ↔ ∀ a, (B a).PosDef := by
  constructor
  · intro h a
    let emb (j : Fin (d a)) := e ⟨a,j⟩
    have hinj : Function.Injective emb := fun i j h => Sigma.mk.inj_iff.mp (e.injective h) |>.2 |> eq_of_heq
    have hh := h.submatrix hinj
    have he : (blocks e ℝ B).submatrix emb emb = B a := by ext; simp [emb]
    rwa [he] at hh
  · intro h
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
      obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
      by_cases hab : a = b
      · subst b
        simpa [conjTranspose_apply] using (h a).isHermitian.apply i j
      · simp [conjTranspose_apply, hab, Ne.symm hab]
    · intro x hx
      have split : star x ⬝ᵥ (blocks e ℝ B *ᵥ x) =
          ∑ a, star (part e x a) ⬝ᵥ (B a *ᵥ part e x a) := by
        simp only [← blocks_mulVec e B x, dotProduct, part, Pi.star_apply]
        exact sum_coords e _
      rw [split]
      apply Finset.sum_pos'
      · intro a _
        exact (h a).posSemidef.dotProduct_mulVec_nonneg _
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        obtain ⟨⟨a,j⟩,rfl⟩ := e.surjective i
        exact ⟨a, Finset.mem_univ _, (h a).dotProduct_mulVec_pos
          (fun he => hi (congrFun he j))⟩

theorem periodPoints_directSum_iff (x : Fin N → ℝ) :
    x ∈ periodPoints (directSum e F) ↔ ∀ a, part e x a ∈ periodPoints (F a) := by
  let A := fun a => adjointMatrix (F a) ℝ (part e x a)
  let K := fun a => killingMatrix (F a) ℝ
  have h2 (X : Matrix (Fin N) (Fin N) ℝ) : (2 : ℝ) • X = X + X := by
    ext; simp [two_mul]
  have h2' (a : Fin m) (X : Matrix (Fin (d a)) (Fin (d a)) ℝ) : (2 : ℝ) • X = X + X := by
    ext; simp [two_mul]
  change _ ∧ _ ↔ ∀ a, _ ∧ _
  simp only [adjointMatrix_directSum, killingMatrix_directSum, h2, h2']
  change (blocks e ℝ A)^3 = -(blocks e ℝ A) ∧
    (-(blocks e ℝ K * (1 + ((blocks e ℝ A)^2 + (blocks e ℝ A)^2)))).PosDef ↔ _
  rw [← map_neg, ← map_pow, (blocks_injective e).eq_iff,
    ← map_pow, ← map_add, ← (blocks e ℝ).map_one, ← map_add, ← map_mul, ← map_neg,
    blocks_posDef_iff]
  exact ⟨fun ⟨ha,hp⟩ a => ⟨congrFun ha a,hp a⟩, fun h => ⟨funext fun a => (h a).1, fun a => (h a).2⟩⟩

/-- Assemble vectors by the same enumeration as the structure constants. -/
def assemble {R : Type*} (x : ∀ a, Fin (d a) → R) (i : Fin N) : R :=
  x (e.symm i).1 (e.symm i).2

@[simp] theorem part_assemble {R : Type*} (x : ∀ a, Fin (d a) → R) (a) :
    part e (assemble e x) a = x a := by
  funext i
  unfold part assemble
  rw [Equiv.symm_apply_apply]

@[simp] theorem assemble_part {R : Type*} (x : Fin N → R) : assemble e (part e x) = x := by
  funext i
  simp [assemble, part]

variable (J₀ : Fin N → ℝ)

/-- The connected domain of the m-ary direct sum is the product of the individual domains. -/
theorem hermitianDomain_directSum_iff (hJ : J₀ ∈ periodPoints (directSum e F)) (x : Fin N → ℝ) :
    x ∈ hermitianDomain (directSum e F) J₀ ↔
    ∀ a, part e x a ∈ hermitianDomain (F a) (part e J₀ a) := by
  let P := periodPoints (directSum e F)
  let D := fun a => hermitianDomain (F a) (part e J₀ a)
  have hpre : IsPreconnected (Set.univ.pi D) := isPreconnected_univ_pi
    (fun _ => isPreconnected_connectedComponentIn)
  have hc : Continuous (assemble e (R := ℝ)) := continuous_pi fun i =>
    (continuous_apply _).comp (continuous_apply _)
  constructor
  · intro hx a
    let f := fun x : Fin N → ℝ => part e x a
    have hf : Continuous f := continuous_pi fun _ => continuous_apply _
    have hP : f '' P ⊆ periodPoints (F a) := by
      rintro _ ⟨y,hy,rfl⟩
      exact (periodPoints_directSum_iff e F _).1 hy a
    exact connectedComponentIn_mono _ hP (hf.continuousOn.mapsTo_connectedComponentIn hJ hx)
  · intro hx
    have hsub : assemble e '' (Set.univ.pi D) ⊆ P := by
      rintro _ ⟨y,hy,rfl⟩
      apply (periodPoints_directSum_iff e F _).2
      intro a
      rw [part_assemble]
      exact connectedComponentIn_subset _ _ (hy a (Set.mem_univ _))
    have hbase : J₀ ∈ assemble e '' (Set.univ.pi D) := by
      exact ⟨part e J₀, fun a _ => mem_connectedComponentIn
        ((periodPoints_directSum_iff e F _).1 hJ a), assemble_part ..⟩
    exact (hpre.image _ hc.continuousOn).subset_connectedComponentIn hbase hsub
      ⟨part e x, fun a _ => hx a, assemble_part ..⟩

/-- The block diagonal embedding of unimodular matrices. -/
def blockGL : (∀ a, GL (Fin (d a)) ℤ) →* GL (Fin N) ℤ :=
  (Units.map (blocks e ℤ).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

theorem blockGL_val (g) : (blockGL e g).val = blocks e ℤ (fun a => (g a).val) := rfl

theorem blocks_cast (R : Type) [CommRing R] (B) :
    (blocks e ℤ B).map (Int.cast : ℤ → R) = blocks e R (fun a => (B a).map Int.cast) := by
  ext i j
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
  by_cases h : a = b <;> subst_vars <;> simp_all

theorem blockGL_action (g) (x : Fin N → ℝ) (a) :
    part e (arithmeticAction (blockGL e g) x) a = arithmeticAction (g a) (part e x a) := by
  unfold arithmeticAction
  rw [blockGL_val, blocks_cast, blocks_mulVec]

theorem isAut_blockGL (hJ : J₀ ∈ periodPoints (directSum e F))
    (g : ∀ a, GL (Fin (d a)) ℤ) (hg : ∀ a, IsAut (F a) (part e J₀ a) (g a)) :
    IsAut (directSum e F) J₀ (blockGL e g) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [blockGL_val, adjointMatrix_directSum, adjointMatrix_directSum, ← map_mul, ← map_mul]
    congr 1
    funext a
    simp only [Pi.mul_apply, blocks_mulVec]
    exact (hg a).1 _
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply (hermitianDomain_directSum_iff e F J₀ hJ _).2
      intro a
      rw [blockGL_action, ← (hg a).2]
      exact ⟨_, (hermitianDomain_directSum_iff e F J₀ hJ _).1 hx a, rfl⟩
    · intro hy
      have hy' := (hermitianDomain_directSum_iff e F J₀ hJ _).1 hy
      have hex a : ∃ x ∈ hermitianDomain (F a) (part e J₀ a),
          arithmeticAction (g a) x = part e y a := by
        change part e y a ∈ arithmeticAction (g a) '' _
        rw [(hg a).2]
        exact hy' a
      choose x hx he using hex
      refine ⟨assemble e x, (hermitianDomain_directSum_iff e F J₀ hJ _).2 (by simpa using hx), ?_⟩
      funext j
      obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective j
      exact congrFun ((blockGL_action e g (assemble e x) a).trans ((congrArg (arithmeticAction (g a))
        (part_assemble e x a)).trans (he a))) i

/-- The subgroup denoted by the product inside the ambient general linear group. -/
def productGroup (Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)) : Subgroup (GL (Fin N) ℤ) :=
  (Subgroup.pi Set.univ Γ).map (blockGL e)

/-- The level of an already block-diagonal group element is tested block by block. -/
theorem blockGL_congruent_iff (M : ℕ) (g : ∀ a, GL (Fin (d a)) ℤ) :
    reduction M (blockGL e g) = 1 ↔ ∀ a, reduction M (g a) = 1 := by
  simp only [reduction_eq_one_iff, blockGL_val, ← (blocks e ℤ).map_one, ← map_sub]
  constructor
  · intro h a i j
    simpa using h (e ⟨a,i⟩) (e ⟨a,j⟩)
  · intro h i j
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
    by_cases hab : a = b
    · subst b
      simpa using h a i j
    · simp [hab]

/-- Proposition 2.3(2), the exact intersection identity, for every modulus. -/
theorem productGroup_inter_congruence (hJ : J₀ ∈ periodPoints (directSum e F))
    (Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ))
    (hΓ : ∀ a, Γ a ≤ autGroup (F a) (part e J₀ a)) (M : ℕ) :
    productGroup e Γ ⊓ congruenceSubgroup (directSum e F) J₀ M =
      productGroup e (fun a => Γ a ⊓ congruenceSubgroup (F a) (part e J₀ a) M) := by
  ext g
  constructor
  · rintro ⟨⟨b,hb,rfl⟩, hc⟩
    have hk := (congruenceSubgroup_eq_inf_ker _ _ _ ▸ hc).2
    refine ⟨b, fun a _ => ⟨hb a (Set.mem_univ _), ?_⟩, rfl⟩
    rw [congruenceSubgroup_eq_inf_ker]
    exact ⟨hΓ a (hb a (Set.mem_univ _)), (blockGL_congruent_iff e M b).1 hk a⟩
  · rintro ⟨b,hb,rfl⟩
    refine ⟨⟨b, fun a _ => (hb a (Set.mem_univ _)).1,rfl⟩, ?_⟩
    rw [congruenceSubgroup_eq_inf_ker]
    have hc a := (hb a (Set.mem_univ _)).2
    simp only [congruenceSubgroup_eq_inf_ker] at hc
    exact ⟨isAut_blockGL e F J₀ hJ b (fun a => (hc a).1),
      (blockGL_congruent_iff e M b).2 fun a => (hc a).2⟩

/-- In particular the factorwise level-three subgroup on the square is already at level three. -/
theorem product_level_three (hJ : J₀ ∈ periodPoints (directSum e F))
    (Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)) :
    let Γ' := fun a => Γ a ⊓ congruenceSubgroup (F a) (part e J₀ a) 3
    productGroup e Γ' ⊓ congruenceSubgroup (directSum e F) J₀ 3 = productGroup e Γ' := by
  dsimp only
  rw [productGroup_inter_congruence e F J₀ hJ _ (fun a g h => ?_)]
  · simp
  · rw [congruenceSubgroup_eq_inf_ker] at h
    exact h.2.1

/-- Diagonal submatrix on the original a-th summand. -/
def diagonalPart {R : Type*} (T : Matrix (Fin N) (Fin N) R) (a : Fin m) :=
  T.submatrix (fun i : Fin (d a) => e ⟨a,i⟩) (fun i : Fin (d a) => e ⟨a,i⟩)

private theorem diagonalPart_mul_blocks {R : Type*} [CommRing R] (T) (B) (a) :
    diagonalPart e (T * blocks e R B) a = diagonalPart e T a * B a := by
  ext i j
  change (∑ k, T (e ⟨a,i⟩) k * blocks e R B k (e ⟨a,j⟩)) = _
  rw [sum_coords e, Finset.sum_eq_single a]
  · simp [Matrix.mul_apply, diagonalPart]
  · intro b _ h
    simp [h]
  · simp

private theorem diagonalPart_blocks_mul {R : Type*} [CommRing R] (B) (T) (a) :
    diagonalPart e (blocks e R B * T) a = B a * diagonalPart e T a := by
  ext i j
  change (∑ k, blocks e R B (e ⟨a,i⟩) k * T k (e ⟨a,j⟩)) = _
  rw [sum_coords e, Finset.sum_eq_single a]
  · simp [Matrix.mul_apply, diagonalPart]
  · intro b _ h
    simp [Ne.symm h]
  · simp

/-- A base period point forces the integral adjoint representation to have zero kernel. -/
theorem eq_zero_of_adjoint_zero (hJ : J ∈ periodPoints L) (x : Fin n → ℤ)
    (hx : adjointMatrix L ℤ x = 0) : x = 0 := by
  have hr : (killingMatrix L ℝ).det ≠ 0 := by
    have hn := hJ.2.det_pos.ne'
    rw [det_neg, det_mul] at hn
    exact fun he => hn (by simp [he])
  have hm : (Int.castRingHom ℝ).mapMatrix (killingMatrix L ℤ) = killingMatrix L ℝ := by
    ext i j
    simp [killingMatrix, RingHom.mapMatrix_apply]
  have hd : (killingMatrix L ℤ).det ≠ 0 := by
    intro he
    apply hr
    rw [← hm, ← RingHom.map_det, he, map_zero]
  apply mulVec_injective_of_det_ne_zero hd
  rw [mulVec_zero]
  funext i
  have hi := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => ((L.c i)*A).trace) hx
  have hc (j) : (L.c j).map (Int.cast : ℤ → ℤ) = L.c j := by ext; simp
  change ((L.c i) * (∑ j, x j • (L.c j).map Int.cast)).trace = ((L.c i)*0).trace at hi
  simp only [hc, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, mul_zero, Matrix.trace_zero] at hi
  simpa [killingMatrix, mulVec, dotProduct, mul_comm] using hi

/-- Nontrivial reduction detects a nonsingular diagonal block over the rationals. -/
theorem diagonalPart_det_ne_zero {M : ℕ} (hM : 2 ≤ M) (g : GL (Fin N) ℤ)
    (hg : reduction M g = 1) (a : Fin m) : (diagonalPart e g.val a).det ≠ 0 := by
  let _ : Fact (1 < M) := ⟨hM⟩
  let f := Int.castRingHom (ZMod M)
  have h : f.mapMatrix (diagonalPart e g.val a) = 1 := by
    ext i j
    have hij := congrArg (fun z : GL (Fin N) (ZMod M) => z.val (e ⟨a,i⟩) (e ⟨a,j⟩)) hg
    change f (g.val _ _) = (1 : Matrix (Fin N) (Fin N) (ZMod M)) _ _ at hij
    change f (g.val _ _) = _
    simpa [Matrix.one_apply] using hij
  intro hz
  have hc := congrArg Matrix.det h
  rw [← RingHom.map_det, hz, map_zero, det_one] at hc
  exact zero_ne_one hc

/-- Proposition 2.3(2), no automorphism at level M ≥ 2 can move a vector
of one summand into a different summand. All off-diagonal blocks vanish. -/
theorem congruence_off_diagonal_zero (hJ : J₀ ∈ periodPoints (directSum e F))
    {M : ℕ} (hM : 2 ≤ M) {g : GL (Fin N) ℤ}
    (hg : g ∈ congruenceSubgroup (directSum e F) J₀ M)
    {a b : Fin m} (hab : a ≠ b) (i : Fin (d a)) (j : Fin (d b)) :
    g.val (e ⟨a,i⟩) (e ⟨b,j⟩) = 0 := by
  rw [congruenceSubgroup_eq_inf_ker] at hg
  let x : Fin N → ℤ := Pi.single (e ⟨b,j⟩) 1
  have hz : part e x a = 0 := by
    funext k
    change (Pi.single (e ⟨b,j⟩) 1 : Fin N → ℤ) (e ⟨a,k⟩) = 0
    apply Pi.single_eq_of_ne
    exact fun he => hab (congrArg Sigma.fst (e.injective he))
  have he := congrArg (fun T => diagonalPart e T a) (hg.1.1 x)
  rw [adjointMatrix_directSum, adjointMatrix_directSum, diagonalPart_mul_blocks,
    diagonalPart_blocks_mul, hz] at he
  have hr := (isRegular_of_isLeftRegular_det
    (IsRegular.of_ne_zero (diagonalPart_det_ne_zero e hM g hg.2 a)).left).right
  have ha : adjointMatrix (F a) ℤ (part e (g.val *ᵥ x) a) = 0 := by
    apply hr
    simpa [adjointMatrix] using he.symm
  have hv := eq_zero_of_adjoint_zero (F a) (part e J₀ a)
    ((periodPoints_directSum_iff e F _).1 hJ a) _ ha
  simpa [part, x, mulVec_single_one] using congrFun hv i

private theorem isAut_of_blockGL (hJ : J₀ ∈ periodPoints (directSum e F))
    (g : ∀ a, GL (Fin (d a)) ℤ) (hg : IsAut (directSum e F) J₀ (blockGL e g)) (a) :
    IsAut (F a) (part e J₀ a) (g a) := by
  classical
  refine ⟨fun x => ?_, ?_⟩
  · let v := assemble e (Pi.single a x)
    have hv : part e v a = x := by simp [v]
    have h := hg.1 v
    rw [blockGL_val, adjointMatrix_directSum, adjointMatrix_directSum, ← map_mul, ← map_mul,
      (blocks_injective e).eq_iff] at h
    simpa only [Pi.mul_apply, blocks_mulVec, hv] using congrFun h a
  · let D := hermitianDomain (directSum e F) J₀
    let Da := hermitianDomain (F a) (part e J₀ a)
    have surj : (fun v : Fin N → ℝ => part e v a) '' D = Da := by
      ext y
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact (hermitianDomain_directSum_iff e F J₀ hJ _).1 hv a
      · intro hy
        let w := Function.update (part e J₀) a y
        refine ⟨assemble e w, (hermitianDomain_directSum_iff e F J₀ hJ _).2 ?_, by simp [w]⟩
        intro b
        by_cases hb : b = a
        · subst b
          simpa [w] using hy
        · simpa [w,hb,hermitianDomain] using mem_connectedComponentIn ((periodPoints_directSum_iff e F _).1 hJ b)
    change arithmeticAction (g a) '' Da = Da
    conv_lhs => rw [← surj, ← Set.image_comp]
    rw [show arithmeticAction (g a) ∘ (fun v => part e v a) =
        (fun v => part e v a) ∘ arithmeticAction (blockGL e g) from
      funext fun x => (blockGL_action e g x a).symm, Set.image_comp, hg.2, surj]

/-- One-sided rational summand preservation is sufficient: if all off-diagonal
entries vanish, the inverse of each diagonal block is supplied by the same block
of the ambient integral inverse. -/
theorem mem_productAut_of_off_diagonal (hJ : J₀ ∈ periodPoints (directSum e F))
    {g : GL (Fin N) ℤ} (hg : IsAut (directSum e F) J₀ g)
    (hz : ∀ {a b : Fin m}, a ≠ b → ∀ i j, g.val (e ⟨a,i⟩) (e ⟨b,j⟩) = 0) :
    g ∈ productGroup e (fun a => autGroup (F a) (part e J₀ a)) := by
  have hd : blocks e ℤ (diagonalPart e g.val) = g.val := by
    ext i j
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective j
    by_cases h : a = b
    · subst b
      simp [diagonalPart]
    · rw [blocks_other e _ h, hz h]
  have h1 a : diagonalPart e (1 : Matrix (Fin N) (Fin N) ℤ) a = 1 := by
    ext i j
    simp [diagonalPart, Matrix.one_apply]
  let b (a : Fin m) : GL (Fin (d a)) ℤ :=
    ⟨diagonalPart e g.val a, diagonalPart e g⁻¹.val a,
      by have h := congrArg (fun T => diagonalPart e T a) (Units.mul_inv g)
         rwa [← hd, diagonalPart_blocks_mul, h1] at h,
      by have h := congrArg (fun T => diagonalPart e T a) (Units.inv_mul g)
         rwa [← hd, diagonalPart_mul_blocks, h1] at h⟩
  have he : blockGL e b = g := Units.ext hd
  exact ⟨b, fun a _ => isAut_of_blockGL e F J₀ hJ b (he.symm ▸ hg) a, he⟩

/-- The rational coordinate ideal of an original summand, in the actual bracket. -/
def ratSummand (a : Fin m) : LieIdeal ℚ (Carrier (directSum e F) ℚ) where
  carrier := {x | ∀ b, b ≠ a → part e x b = 0}
  zero_mem' := by intro b _; rfl
  add_mem' := by
    intro x y hx hy b hb
    change part e x b + part e y b = 0
    rw [hx b hb, hy b hb, add_zero]
  smul_mem' := by
    intro r x hx b hb
    change r • part e x b = 0
    rw [hx b hb, smul_zero]
  lie_mem := by
    intro x y hy b hb
    change Fin N → ℚ at x y
    change part e (adjointMatrix (directSum e F) ℚ x *ᵥ y) b = 0
    rw [adjointMatrix_directSum, blocks_mulVec, hy b hb, mulVec_zero]

/-- Extension by zero into one rational coordinate ideal. -/
def ratSummandIncl (a : Fin m) (y : Fin (d a) → ℚ) : ratSummand e F a :=
  ⟨assemble e (Pi.single a y), by
    intro b hb
    rw [part_assemble, Pi.single_eq_of_ne hb]⟩

/-- A coordinate ideal, with its inherited bracket, is exactly the original rational Lie algebra. -/
def ratSummandEquiv (a : Fin m) : ratSummand e F a ≃ₗ⁅ℚ⁆ Carrier (F a) ℚ where
  toFun x := part e x.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by
    intro x y
    change part e (adjointMatrix (directSum e F) ℚ (x.val : Fin N → ℚ) *ᵥ (y.val : Fin N → ℚ)) a =
      adjointMatrix (F a) ℚ (part e x.val a) *ᵥ part e y.val a
    exact (congrArg (fun T => part e (T *ᵥ (y.val : Fin N → ℚ)) a)
      (adjointMatrix_directSum e F ℚ (x.val : Fin N → ℚ))).trans (blocks_mulVec e _ _ a)
  invFun := ratSummandIncl e F a
  right_inv y := (part_assemble e _ a).trans (Pi.single_eq_same _ _)
  left_inv x := by
    apply Subtype.ext
    let v : Fin N → ℚ := x.val
    change assemble e (Pi.single a (part e v a)) = v
    calc
      _ = assemble e (part e v) := by
        apply congrArg (assemble e (R := ℚ))
        funext b
        by_cases h : b = a
        · subst b
          exact Pi.single_eq_same _ _
        · rw [Pi.single_eq_of_ne h]
          exact (x.property b h).symm
      _ = v := assemble_part e v

@[simp] theorem mem_ratSummand (a : Fin m) (x : Carrier (directSum e F) ℚ) :
    x ∈ ratSummand e F a ↔ ∀ b, b ≠ a → part e x b = 0 := Iff.rfl

theorem disjoint_ratSummand {a b : Fin m} (hab : a ≠ b) :
    Disjoint (ratSummand e F a) (ratSummand e F b) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  change x = 0
  funext i
  obtain ⟨⟨c,i⟩,rfl⟩ := e.surjective i
  by_cases hc : c = a
  · subst c
    exact congrFun (hx.2 _ hab) i
  · exact congrFun (hx.1 _ hc) i

theorem iSup_ratSummand_eq_top : (⨆ a, ratSummand e F a) = ⊤ := by
  classical
  apply top_unique
  intro x _
  let v (a : Fin m) : Carrier (directSum e F) ℚ := assemble e (Pi.single a (part e x a))
  have hv (a) : v a ∈ ratSummand e F a := by
    intro b hb
    simp [v, Pi.single_eq_of_ne hb]
  have hx : x = ∑ a, v a := by
    funext i
    obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective i
    change _ = ((∑ a, v a : Fin N → ℚ) _)
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · exact (congrFun (part_assemble e (Pi.single b (part e x b)) b) i |>.trans
        (congrFun (Pi.single_eq_same b _) i)).symm
    · intro a _ hab
      exact congrFun (hv a b (Ne.symm hab)) i
    · simp
  rw [hx]
  exact sum_mem fun a _ => (le_iSup (ratSummand e F) a) (hv a)

/-- Binary rational coordinate ideals are complementary, including rank-zero blocks. -/
theorem isCompl_ratSummand_pair {r : Fin 2 → ℕ} (e : BlockCoord r ≃ Fin N)
    (F : ∀ a, LieLattice (r a)) :
    IsCompl (ratSummand e F 0) (ratSummand e F 1) := by
  refine ⟨disjoint_ratSummand e F (by decide), ?_⟩
  rw [codisjoint_iff]
  apply top_unique
  rw [← iSup_ratSummand_eq_top e F]
  apply iSup_le
  intro a
  fin_cases a
  · exact le_sup_left
  · exact le_sup_right

/-- For an actual automorphism, sending each rational coordinate ideal into
itself characterizes the product of the integral automorphism groups. -/
theorem mem_productAut_iff_preserves_summands (hJ : J₀ ∈ periodPoints (directSum e F))
    (g : autGroup (directSum e F) J₀) :
    g.val ∈ productGroup e (fun a => autGroup (F a) (part e J₀ a)) ↔
    ∀ a, Set.MapsTo (autToRatLieEquiv (directSum e F) J₀ g) (ratSummand e F a) (ratSummand e F a) := by
  constructor
  · rintro ⟨b,_,he⟩ a x hx c hc
    change Fin N → ℚ at x
    change part e (g.val.val.map (Int.cast : ℤ → ℚ) *ᵥ x) c = 0
    rw [← he, blockGL_val, blocks_cast, blocks_mulVec, hx c hc, mulVec_zero]
  · intro h
    apply mem_productAut_of_off_diagonal e F J₀ hJ g.property
    intro a b hab i j
    let x : Carrier (directSum e F) ℚ := Pi.single (e ⟨b,j⟩) 1
    have hx : x ∈ ratSummand e F b := by
      intro c hc
      funext k
      apply Pi.single_eq_of_ne
      exact fun he => hc (congrArg Sigma.fst (e.injective he))
    have hv := congrFun (h b hx a hab) i
    change (g.val.val.map (Int.cast : ℤ → ℚ) *ᵥ (Pi.single (e ⟨b,j⟩) 1)) (e ⟨a,i⟩) = 0 at hv
    simpa [mulVec_single_one] using hv

theorem mem_productAut_iff_map_le (hJ : J₀ ∈ periodPoints (directSum e F))
    (g : autGroup (directSum e F) J₀) :
    g.val ∈ productGroup e (fun a => autGroup (F a) (part e J₀ a)) ↔
    ∀ a, LieIdeal.map (autToRatLieEquiv (directSum e F) J₀ g).toLieHom (ratSummand e F a) ≤
      ratSummand e F a := by
  simp only [mem_productAut_iff_preserves_summands e F J₀ hJ, LieIdeal.map_le,
    Set.mapsTo_iff_image_subset, LieEquiv.coe_toLieHom]

/-- Principal level M ≥ 2 lies in the product of the actual factor automorphism groups. -/
theorem congruence_le_product_aut (hJ : J₀ ∈ periodPoints (directSum e F))
    {M : ℕ} (hM : 2 ≤ M) :
    congruenceSubgroup (directSum e F) J₀ M ≤ productGroup e (fun a => autGroup (F a) (part e J₀ a)) := by
  intro g hg
  exact mem_productAut_of_off_diagonal e F J₀ hJ ((mem_congruenceSubgroup_iff _ _ _ _).1 hg).1
    (fun h i j => congruence_off_diagonal_zero e F J₀ hJ hM hg h i j)

/-- Multiplication of the outer coset cover with the factorwise Appendix A covers. -/
theorem index_product_of_cover (hJ : J₀ ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J₀ a) (Γ a) (s a))
    {H : Subgroup (GL (Fin N) ℤ)} {k : ℕ} (hH : Index (directSum e F) J₀ H k)
    (hsub : H ≤ productGroup e (fun a => autGroup (F a) (part e J₀ a))) :
    Index (directSum e F) J₀ (productGroup e Γ) (k * ∏ a, s a) := by
  classical
  obtain ⟨_, T, hT, cover⟩ := hH
  choose R hR hcov using fun a => (hΓ a).2
  let S := (Fintype.piFinset R).image (blockGL e)
  refine ⟨?_, T * S, ?_, ?_⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact isAut_blockGL e F J₀ hJ g fun a => (hΓ a).1 _ (hg a (Set.mem_univ _))
  · exact Finset.card_mul_le.trans (Nat.mul_le_mul hT (Finset.card_image_le.trans
      ((Fintype.card_piFinset R).le.trans (Finset.prod_le_prod (fun a _ => hR a)))))
  · intro g hg
    obtain ⟨t, ht, htg⟩ := cover g hg
    obtain ⟨b,hb,he⟩ := hsub htg
    choose r hr hk using fun a => hcov a (b a) (hb a (Set.mem_univ _))
    refine ⟨t * blockGL e r, Finset.mul_mem_mul ht (Finset.mem_image.mpr
      ⟨r, Fintype.mem_piFinset.2 hr, rfl⟩), r⁻¹ * b, fun a _ => hk a, ?_⟩
    rw [map_mul, map_inv, he, _root_.mul_inv_rev, mul_assoc]

/-- Unconditional arithmeticity of arbitrary direct products with an explicit index. -/
theorem index_directSum (hJ : J₀ ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J₀ a) (Γ a) (s a)) :
    Index (directSum e F) J₀ (productGroup e Γ) (2 ^ (N^2) * ∏ a, s a) := by
  let A := autGroup (directSum e F) J₀
  have hA : Index (directSum e F) J₀ A 1 :=
    ⟨fun _ h => h, {1}, by simp, fun g hg => ⟨1, by simp, by simpa only [inv_one, one_mul] using (show g ∈ A from hg)⟩⟩
  have h₂ := index_inter_congruence _ _ 2 hA
  rw [one_mul] at h₂
  exact index_product_of_cover e F J₀ hJ hΓ h₂
    (inf_le_right.trans (congruence_le_product_aut e F J₀ hJ (M := 2) le_rfl))

/-- Additivity of the paper's natural-number half-rank, using the evenness of
the period ranks before dividing their sum by two. -/
theorem complexDimension_directSum (hJ : J₀ ∈ periodPoints (directSum e F)) :
    complexDimension (directSum e F) J₀ = ∑ a, complexDimension (F a) (part e J₀ a) := by
  let A := fun a => adjointMatrix (F a) ℝ (part e J₀ a)
  have hp a := ((periodPoints_directSum_iff e F _).1 hJ a).1
  have hr : (adjointMatrix (directSum e F) ℝ J₀).rank = ∑ a, (A a).rank := by
    have ht := rank_trace_period hJ.1
    rw [adjointMatrix_directSum, ← map_pow, ← map_neg, trace_blocks] at ht
    change ((blocks e ℝ A).rank : ℝ) = ∑ a, (-(A a ^ 2)).trace at ht
    rw [adjointMatrix_directSum]
    have htrace (a) : (-(A a ^ 2)).trace = ((A a).rank : ℝ) := (rank_trace_period (hp a)).symm
    simp_rw [htrace] at ht
    exact_mod_cast ht
  unfold complexDimension
  rw [hr]
  change (∑ a, (A a).rank) / 2 = ∑ a, (A a).rank / 2
  have he (a) : (A a).rank = 2 * (plusProjector ((A a).map Complex.ofReal)).rank :=
    (twice_plus_rank (hp a)).symm
  simp_rw [he]
  rw [← Finset.mul_sum]
  simp

include e in
/-- The rank and the largest smallness parameter are both bounded by the sum. -/
theorem directSum_small_parameter_le {s : Fin m → ℕ} (hs : ∀ a, Small (F a) (s a)) :
    max N (Finset.univ.sup s) ≤ ∑ a, s a := by
  have hN : N = ∑ a, d a := by simpa [BlockCoord, Fintype.card_sigma] using
    (Fintype.card_congr e).symm
  rw [hN]
  exact max_le (Finset.sum_le_sum fun a _ => (hs a).1)
    (Finset.sup_le fun a ha => Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) ha)

/-- An orbit cover in the genuine automorphism group. If fixing the supplied
object preserves the blocks, its orbit bounds the extra product-index factor. -/
theorem index_product_of_action (hJ : J₀ ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J₀ a) (Γ a) (s a))
    {X : Type*} [MulAction (autGroup (directSum e F) J₀) X] (x : X)
    [Finite (MulAction.orbit (autGroup (directSum e F) J₀) x)]
    (hfix : ∀ g : autGroup (directSum e F) J₀, g • x = x →
      g.val ∈ productGroup e (fun a => autGroup (F a) (part e J₀ a))) :
    Index (directSum e F) J₀ (productGroup e Γ)
      ((MulAction.stabilizer (autGroup (directSum e F) J₀) x).index * ∏ a, s a) := by
  classical
  let G := autGroup (directSum e F) J₀
  let H := MulAction.stabilizer G x
  have : Finite (G ⧸ H) := Finite.of_equiv (MulAction.orbit G x)
    (MulAction.orbitEquivQuotientStabilizer G x)
  let _ := Fintype.ofFinite (G ⧸ H)
  apply index_product_of_cover e F J₀ hJ hΓ (H := H.map G.subtype)
  · refine ⟨?_, Finset.univ.image (fun q : G ⧸ H => q.out.val), ?_, ?_⟩
    · rintro _ ⟨g,_,rfl⟩
      exact g.property
    · exact Finset.card_image_le.trans (by simp [Subgroup.index, Nat.card_eq_fintype_card, H, G])
    · intro g hg
      let t : G := ⟨g,hg⟩
      let q : G ⧸ H := t
      exact ⟨q.out.val, Finset.mem_image.mpr ⟨q, Finset.mem_univ _,rfl⟩,
        q.out⁻¹ * t, QuotientGroup.eq.mp (QuotientGroup.out_eq' q), rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact hfix g hg

/-- For an action on r labels, the pointwise kernel costs at most r! cosets. -/
theorem index_product_of_permutation (hJ : J₀ ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J₀ a) (Γ a) (s a))
    {α : Type*} [Fintype α] (π : autGroup (directSum e F) J₀ →* Equiv.Perm α)
    (hker : ∀ g ∈ π.ker, g.val ∈ productGroup e (fun a => autGroup (F a) (part e J₀ a))) :
    Index (directSum e F) J₀ (productGroup e Γ) ((Fintype.card α).factorial * ∏ a, s a) := by
  let G := autGroup (directSum e F) J₀
  classical
  let _ : MulAction G (Equiv.Perm α) := MulAction.compHom _ π
  have h := index_product_of_action e F J₀ hJ hΓ (1 : Equiv.Perm α) (by
    intro g hg
    apply hker g
    change π g * 1 = 1 at hg
    simpa using hg)
  obtain ⟨ha,T,hT,hc⟩ := h
  refine ⟨ha,T,hT.trans (Nat.mul_le_mul_right _ ?_),hc⟩
  rw [MulAction.index_stabilizer]
  exact (Set.ncard_le_card _).trans_eq (by simp [Fintype.card_perm])

/-- For a distinguished subset of r labels, only the binomial factor is needed. -/
theorem index_product_of_subset_action (hJ : J₀ ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J₀ a) (Γ a) (s a))
    {α : Type*} [Fintype α] [DecidableEq α] [MulAction (autGroup (directSum e F) J₀) α] (S : Finset α)
    (hfix : ∀ g : autGroup (directSum e F) J₀, g • S = S →
      g.val ∈ productGroup e (fun a => autGroup (F a) (part e J₀ a))) :
    Index (directSum e F) J₀ (productGroup e Γ) ((Fintype.card α).choose S.card * ∏ a, s a) := by
  obtain ⟨ha,T,hT,hc⟩ := index_product_of_action e F J₀ hJ hΓ S hfix
  exact ⟨ha,T,hT.trans (Nat.mul_le_mul_right _ (by simpa using
    (index_finset_stabilizer_le_choose (G := autGroup (directSum e F) J₀) S))),hc⟩

end DirectSum

/-- The two-copy enumeration of coordinates used in Lemma 3.3(1). -/
def squareCoords (n : ℕ) : BlockCoord (fun _ : Fin 2 => n) ≃ Fin (2*n) :=
  finSigmaFinEquiv.trans (finCongr (by simp))

abbrev squareLattice := directSum (squareCoords n) (fun _ => L)
abbrev squarePoint := assemble (squareCoords n) (fun _ => J)
abbrev squareGroup (Γ : Subgroup (GL (Fin n) ℤ)) := productGroup (squareCoords n) (fun _ => Γ)

@[simp] theorem square_periodPoints (hJ : J ∈ periodPoints L) :
    squarePoint J ∈ periodPoints (squareLattice L) := by
  apply (periodPoints_directSum_iff ..).2
  intro a
  simpa [squarePoint] using hJ

theorem square_small {s : ℕ} (hs : Small L s) : Small (squareLattice L) (2*s) := by
  let F := fun _ : Fin 2 => L
  let e := squareCoords n
  have h := directSum_small e F (s := fun _ => s) (fun _ => hs)
  have hb := directSum_small_parameter_le e F (s := fun _ => s) (fun _ => hs)
  have hk : max (2*n) (Finset.univ.sup (fun _ : Fin 2 => s)) ≤ 2*s := by simpa using hb
  exact ⟨h.1.trans hk, fun i j k => (h.2 i j k).trans (by exact_mod_cast hk)⟩

/-- The exact principal-level equality of Lemma 3.3(1) for the actual square. -/
theorem square_level_three (hJ : J ∈ periodPoints L) (Γ : Subgroup (GL (Fin n) ℤ)) :
    let Γ' := Γ ⊓ congruenceSubgroup L J 3
    squareGroup Γ' ⊓ congruenceSubgroup (squareLattice L) (squarePoint J) 3 = squareGroup Γ' := by
  simpa [squareGroup, squarePoint, squareLattice] using
    (product_level_three (squareCoords n) (fun _ => L) (squarePoint J) (square_periodPoints L J hJ)
      (fun _ => Γ))

/-- The binomial count specializes to the printed s₂' for any action on at most
s labels for which stabilizing the chosen subset preserves the rational factors. -/
theorem square_index_of_subset_action (hJ : J ∈ periodPoints L)
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hs : Small L s) (hΓ : Index L J Γ s)
    {α : Type*} [Fintype α] [DecidableEq α] (hα : Fintype.card α ≤ s)
    [MulAction (autGroup (squareLattice L) (squarePoint J)) α] (S : Finset α)
    (hfix : ∀ g : autGroup (squareLattice L) (squarePoint J), g • S = S →
      g.val ∈ squareGroup (autGroup L J)) :
    let s' := max s (s * 3 ^ (s^2))
    Index (squareLattice L) (squarePoint J) (squareGroup (Γ ⊓ congruenceSubgroup L J 3))
      (max (2*s) (2^s * s'^2)) := by
  let s' := max s (s * 3 ^ (s^2))
  let Γ' := Γ ⊓ congruenceSubgroup L J 3
  have hi (a : Fin 2) : Index L (part (squareCoords n) (squarePoint J) a) Γ' s' := by
    simpa [squarePoint, Γ', s'] using index_level_three L J hs hΓ
  have hfix' : ∀ g : autGroup (squareLattice L) (squarePoint J), g • S = S →
      g.val ∈ productGroup (squareCoords n)
        (fun a => autGroup L (part (squareCoords n) (squarePoint J) a)) := by
    simpa [squareGroup, squarePoint] using hfix
  obtain ⟨ha,T,hT,hc⟩ := index_product_of_subset_action (squareCoords n) (fun _ => L)
    (squarePoint J) (square_periodPoints L J hJ) hi S hfix'
  refine ⟨ha,T,hT.trans ((Nat.mul_le_mul ?_ ?_).trans (le_max_right ..)),hc⟩
  · exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hα)
  · simp [s']

end APZ.ProductIndex
