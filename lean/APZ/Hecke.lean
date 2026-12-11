/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Lattice
public import APZ.ProductIndex

/-! Hecke index transfer for a bounded rational graph, Paper A v1.06, (2.10). -/
@[expose] public section
noncomputable section
namespace APZ.Hecke
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

/-- The integral-to-rational embedding used for both subgroups in the Hecke index. -/
def rationalize : GL (Fin n) ℤ →* GL (Fin n) ℚ :=
  Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom

private theorem cast_injective : Function.Injective ((Int.castRingHom ℚ).mapMatrix :
    Mat n ℤ →+* Mat n ℚ) := by
  intro A B h
  ext i j
  have he : (A i j : ℚ) = (B i j : ℚ) := congrArg (fun X : Mat n ℚ => X i j) h
  exact_mod_cast he

theorem rationalize_injective : Function.Injective (rationalize (n := n)) := by
  intro g h he
  exact Units.ext (cast_injective (congrArg Units.val he))

def realAction (g : GL (Fin n) ℚ) (x : Fin n → ℝ) :=
  (Rat.castHom ℝ).mapMatrix g.val *ᵥ x

private theorem realAction_mul (g h : GL (Fin n) ℚ) (x : Fin n → ℝ) :
    realAction (g*h) x = realAction g (realAction h x) := by
  change (Rat.castHom ℝ).mapMatrix (g.val * h.val) *ᵥ x = _
  rw [map_mul, ← mulVec_mulVec]
  rfl

/-- Rational Lie automorphisms that preserve the selected real component. -/
def rationalAut (L : LieLattice n) (J : Fin n → ℝ) : Subgroup (GL (Fin n) ℚ) where
  carrier := {g | (∀ x, g.val * adjointMatrix L ℚ x =
    adjointMatrix L ℚ (g.val *ᵥ x) * g.val) ∧
    realAction g '' hermitianDomain L J = hermitianDomain L J}
  one_mem' := ⟨by simp, by simp [show realAction (1 : GL (Fin n) ℚ) = id by
    funext x; simp [realAction]]⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x => ?_, ?_⟩
    · change (a.val*b.val)*_ = _*(a.val*b.val)
      rw [mul_assoc, hb.1 x, ← mul_assoc, ha.1, mul_assoc, mulVec_mulVec]
      rfl
    · change realAction (a*b) '' _ = _
      rw [show realAction (a*b) = realAction a ∘ realAction b from funext (realAction_mul a b),
        Set.image_comp, hb.2, ha.2]
  inv_mem' := by
    intro a ha
    refine ⟨fun x => ?_, ?_⟩
    · have h := ha.1 (a⁻¹.val *ᵥ x)
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
      simpa [← mul_assoc, mul_assoc] using
        (congrArg (fun B => a⁻¹.val * B * a⁻¹.val) h).symm
    · calc
        realAction a⁻¹ '' hermitianDomain L J =
            realAction a⁻¹ '' (realAction a '' hermitianDomain L J) := congrArg _ ha.2.symm
        _ = _ := by
          rw [← Set.image_comp, show realAction a⁻¹ ∘ realAction a = id from
            funext fun x => by rw [Function.comp_apply, ← realAction_mul, inv_mul_cancel]
                               simp [realAction]]
          simp

private theorem intertwines_iff_cols (L : LieLattice n) {R : Type} [CommRing R] (A : Mat n R) :
    (∀ x, A * adjointMatrix L R x = adjointMatrix L R (A *ᵥ x) * A) ↔
    ∀ i, A * (L.c i).map (Int.cast : ℤ → R) = adjointMatrix L R (A.col i) * A := by
  constructor
  · intro h i
    simpa [adjointMatrix, Pi.single_apply, ite_smul, mulVec_single_one] using h (Pi.single i 1)
  · intro hc x
    simp only [adjointMatrix, Finset.mul_sum, Matrix.mul_smul, hc]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.sum_mul,
      Matrix.smul_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.col_apply, mul_comm]

theorem rationalize_mem_aut_iff (L : LieLattice n) (J : Fin n → ℝ) (g : GL (Fin n) ℤ) :
    rationalize g ∈ rationalAut L J ↔ IsAut L J g := by
  let f : Mat n ℤ →+* Mat n ℚ := (Int.castRingHom ℚ).mapMatrix
  have hdom : realAction (rationalize g) = arithmeticAction g := by
    funext x
    apply congrArg (fun M : Mat n ℝ => M *ᵥ x)
    ext i j
    change (((g.val i j : ℤ) : ℚ) : ℝ) = _
    simp
  change (_ ∧ realAction (rationalize g) '' _ = _) ↔ (_ ∧ arithmeticAction g '' _ = _)
  rw [hdom, and_congr_left_iff]
  intro _
  rw [intertwines_iff_cols, intertwines_iff_cols]
  apply forall_congr'
  intro i
  have hinj : Function.Injective f := cast_injective
  conv_rhs => rw [← hinj.eq_iff]
  change _ ↔ f (_ * _) = f (_ * _)
  rw [map_mul, map_mul]
  have hcol : f (adjointMatrix L ℤ (g.val.col i)) =
      adjointMatrix L ℚ ((rationalize g).val.col i) := by
    ext a b
    change ((adjointMatrix L ℤ (g.val.col i) a b : ℤ) : ℚ) =
      adjointMatrix L ℚ ((g.val.map (Int.cast : ℤ → ℚ)).col i) a b
    simp only [adjointMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Int.cast_id, Int.cast_sum, Int.cast_mul, Matrix.col_apply]
  rw [hcol]
  have hci : f ((L.c i).map (Int.cast : ℤ → ℤ)) = (L.c i).map (Int.cast : ℤ → ℚ) := by
    ext; simp [f]
  rw [hci]
  rfl

/-- A homomorphism on the ambient group with a controlled finite-index intermediate subgroup. -/
theorem index_transfer {G : Type*} [Group G] (f : G →* G) {H K B : Subgroup G}
    (hKH : K ≤ H) (hk : K.relIndex H ≠ 0) (hb : H.relIndex B ≠ 0)
    (hf : K.map f ≤ B) :
    0 < (H ⊓ H.comap f).relIndex H ∧
    (H ⊓ H.comap f).relIndex H ≤ H.relIndex B * K.relIndex H := by
  rw [Subgroup.inf_relIndex_left]
  have hk' : (H.comap f).relIndex K ≠ 0 := by
    rw [Subgroup.relIndex_comap]
    exact fun h => hb (Subgroup.relIndex_eq_zero_of_le_right hf h)
  have hsmall : ((H.comap f) ⊓ K).relIndex H =
      (H.comap f).relIndex K * K.relIndex H := by
    rw [← Subgroup.relIndex_mul_relIndex ((H.comap f) ⊓ K) K H inf_le_right hKH,
      Subgroup.inf_relIndex_right]
  have hn : ((H.comap f) ⊓ K).relIndex H ≠ 0 := hsmall ▸ mul_ne_zero hk' hk
  refine ⟨Nat.pos_of_ne_zero (fun h => hn (Subgroup.relIndex_eq_zero_of_le_left inf_le_left h)), ?_⟩
  refine (Subgroup.relIndex_le_of_le_left (show H.comap f ⊓ K ≤ H.comap f from inf_le_left) hn).trans ?_
  rw [hsmall, Subgroup.relIndex_comap]
  exact Nat.mul_le_mul_right _ (Subgroup.relIndex_le_of_le_right hf hb)

/-- Integral level qr suffices when q clears φ and r clears its inverse. -/
private theorem conjugate_integral {φ : GL (Fin n) ℚ} {q r : ℕ} {B C : Mat n ℤ}
    (hq : (q : ℚ) • φ.val = (Int.castRingHom ℚ).mapMatrix B)
    (hr : (r : ℚ) • φ⁻¹.val = (Int.castRingHom ℚ).mapMatrix C)
    {g : GL (Fin n) ℤ} (hg : ∀ i j, ((q*r : ℕ) : ℤ) ∣ (g.val - 1) i j) :
    ∃ Z : Mat n ℤ, (Int.castRingHom ℚ).mapMatrix Z =
      ((MulAut.conj φ) (rationalize g)).val := by
  choose d hd using hg
  let D : Mat n ℤ := Matrix.of d
  let f : Mat n ℤ →+* Mat n ℚ := (Int.castRingHom ℚ).mapMatrix
  have hd' : g.val - 1 = ((q*r : ℕ) : ℤ) • D := Matrix.ext fun i j => hd i j
  have hmat : f g.val = 1 + ((q:ℚ)*r) • f D := by
    have h := congrArg f hd'
    rw [map_sub, map_one] at h
    have hs : f (((q*r : ℕ) : ℤ) • D) = ((q:ℚ)*r) • f D := by
      ext i j
      change (((((q*r : ℕ) : ℤ) * D i j : ℤ)) : ℚ) = ((q:ℚ)*r) * (D i j : ℚ)
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hs] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm ..)
  refine ⟨1 + B * D * C, ?_⟩
  change f (1 + B * D * C) = φ.val * f g.val * φ⁻¹.val
  rw [map_add, map_one, map_mul, map_mul, ← hq, ← hr, hmat, Matrix.mul_add, Matrix.add_mul,
    mul_one, Units.mul_inv]
  simp [smul_smul, mul_comm]

private theorem lift_unit {y : GL (Fin n) ℚ} {A B : Mat n ℤ}
    (ha : (Int.castRingHom ℚ).mapMatrix A = y.val)
    (hb : (Int.castRingHom ℚ).mapMatrix B = y⁻¹.val) :
    ∃ z : GL (Fin n) ℤ, rationalize z = y := by
  have hab : A*B = 1 := cast_injective (by rw [map_mul, map_one, ha, hb, Units.mul_inv])
  have hba : B*A = 1 := cast_injective (by rw [map_mul, map_one, ha, hb, Units.inv_mul])
  exact ⟨⟨A, B, hab, hba⟩, Units.ext ha⟩

private theorem index_of_coset_cover {G : Type*} [Group G] {H B : Subgroup G}
    (hHB : H ≤ B) (T : Finset G) (hT : ∀ g ∈ B, ∃ t ∈ T, t⁻¹ * g ∈ H) :
    0 < H.relIndex B ∧ H.relIndex B ≤ T.card := by
  classical
  let Q := B ⧸ H.subgroupOf B
  let rep (t : T) : Q := if ht : t.val ∈ B then QuotientGroup.mk (⟨t.val, ht⟩ : B)
    else QuotientGroup.mk (1 : B)
  have surj : Function.Surjective rep := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨t, ht, hk⟩ := hT g g.property
    have htB : t ∈ B := by simpa using B.mul_mem g.property (B.inv_mem (hHB hk))
    refine ⟨⟨t, ht⟩, ?_⟩
    dsimp only [rep]
    rw [dite_eq_left htB]
    exact QuotientGroup.eq.mpr hk
  let _ : Finite Q := Finite.of_surjective rep surj
  change 0 < Nat.card Q ∧ Nat.card Q ≤ T.card
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_surjective rep surj).trans_eq (by simp)⟩

/-- Index inside the actual rational image, with the preimage under conjugation by φ
representing φ⁻¹ Γ φ. -/
def heckeIndex (Γ : Subgroup (GL (Fin n) ℤ)) (φ : GL (Fin n) ℚ) : ℕ :=
  let H := Γ.map rationalize
  (H ⊓ H.comap (MulAut.conj φ).toMonoidHom).relIndex H

theorem heckeIndex_eq_relIndex (Γ : Subgroup (GL (Fin n) ℤ)) (φ : GL (Fin n) ℚ) :
    heckeIndex Γ φ = let H := Γ.map rationalize
      (H ⊓ H.map (MulAut.conj φ⁻¹).toMonoidHom).relIndex H := by
  simp only [heckeIndex, Subgroup.comap_equiv_eq_map_symm', map_inv]
  rfl

/-- A congruence level whose elements conjugate into integral units gives a finite
Hecke index. The second factor uses the attained residue matrices of Γ. -/
theorem heckeIndex_of_denominators (L : LieLattice n) (J : Fin n → ℝ)
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hΓ : Index L J Γ s)
    {φ : GL (Fin n) ℚ} (hφ : φ ∈ rationalAut L J)
    {q r : ℕ} (hq : 0 < q) (hr : 0 < r) {B C : Mat n ℤ}
    (hB : (q : ℚ) • φ.val = (Int.castRingHom ℚ).mapMatrix B)
    (hC : (r : ℚ) • φ⁻¹.val = (Int.castRingHom ℚ).mapMatrix C) :
    0 < heckeIndex Γ φ ∧ heckeIndex Γ φ ≤ s * (q*r)^(n^2) := by
  classical
  let m := q*r
  let _ : NeZero m := ⟨(Nat.mul_pos hq hr).ne'⟩
  let red := ProductIndex.reduction (ι := Fin n) m
  let K := (Γ ⊓ red.ker).map rationalize
  let H := Γ.map rationalize
  let G := (ProductIndex.autGroup L J).map rationalize
  let f := (MulAut.conj φ).toMonoidHom
  have hKH : K ≤ H := Subgroup.map_mono inf_le_left
  have idxK : K.relIndex H = Nat.card (Γ.map red) := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ rationalize_injective,
      Subgroup.inf_relIndex_left, Subgroup.relIndex_ker]
  have hmpos : 0 < K.relIndex H := idxK ▸ Nat.card_pos
  have hmb : K.relIndex H ≤ m^(n^2) := by
    rw [idxK]
    calc
      _ ≤ Nat.card (Mat n (ZMod m)) := Nat.card_le_card_of_injective
        (fun z : Γ.map red => z.val.val) (Units.val_injective.comp Subtype.val_injective)
      _ = _ := by simp [Mat, Matrix, ← pow_mul, sq]
  have idxH : H.relIndex G = Γ.relIndex (ProductIndex.autGroup L J) :=
    Subgroup.relIndex_map_map_of_injective _ _ rationalize_injective
  obtain ⟨ha, T, hT, cover⟩ := hΓ
  have hcov := index_of_coset_cover (H := Γ) (B := ProductIndex.autGroup L J)
    (fun g hg => ha g hg) T cover
  have hf : K.map f ≤ G := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hlevel {u : GL (Fin n) ℤ} (hu : u ∈ red.ker) :=
      (ProductIndex.reduction_eq_one_iff m u).mp hu
    obtain ⟨A, hA⟩ := conjugate_integral hB hC (hlevel hg.2)
    obtain ⟨D, hD⟩ := conjugate_integral hB hC (hlevel (red.ker.inv_mem hg.2))
    have hinv : (MulAut.conj φ) (rationalize g⁻¹) = ((MulAut.conj φ) (rationalize g))⁻¹ := by
      simp only [map_inv]
    rw [hinv] at hD
    obtain ⟨z, hz⟩ := lift_unit hA hD
    refine ⟨z, (rationalize_mem_aut_iff L J z).1 ?_, hz⟩
    rw [hz]
    exact (rationalAut L J).mul_mem ((rationalAut L J).mul_mem hφ
      ((rationalize_mem_aut_iff L J g).2 (ha g hg.1))) ((rationalAut L J).inv_mem hφ)
  obtain ⟨hpos, hle⟩ := index_transfer f hKH hmpos.ne' (idxH ▸ hcov.1.ne') hf
  exact ⟨hpos, hle.trans (Nat.mul_le_mul ((idxH ▸ hcov.2).trans hT) hmb)⟩

private theorem clear_projection {N : ℕ} (A : Set (Fin N → ℤ)) (src dst : Fin n → Fin N)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (F : Mat n ℚ) (hb : Function.Bijective (fun v : integerSpan A => v.val ∘ src))
    (hF : ∀ v : integerSpan A, v.val ∘ dst = F *ᵥ (v.val ∘ src)) :
    ∃ (q : ℕ) (B : Mat n ℤ), 0 < q ∧ (q : ℝ) ≤ (Real.sqrt n * ω)^n ∧
      (q : ℚ) • F = (Int.castRingHom ℚ).mapMatrix B := by
  let p := (LinearMap.funLeft ℚ ℚ src).comp (integerSpan A).subtype
  have hdim : Module.finrank ℚ (integerSpan A) = n := by
    simpa using (LinearEquiv.ofBijective p hb).finrank_eq
  obtain ⟨q, M, hq, hbound, _, hM⟩ := cramer_standard_matrix A src hω hA hdim
    (fun x hx y hy he => congrArg Subtype.val (@hb.1 ⟨x,hx⟩ ⟨y,hy⟩ he))
  refine ⟨q, M.submatrix dst id, hq, hbound, ?_⟩
  ext i j
  obtain ⟨v, hv⟩ := hb.2 (Pi.single j 1)
  change v.val ∘ src = Pi.single j 1 at hv
  have ht := hF v
  rw [hv, Matrix.mulVec_single_one] at ht
  have he := hM v.val v.property
  rw [hv, Matrix.mulVec_single_one] at he
  exact (congrArg (fun z : ℚ => (q : ℚ)*z) (congrFun ht i).symm).trans
    (congrFun he (dst i))

/-- The bounded integer span is the graph of φ in the two ordered blocks. -/
def SpansGraph (A : Set (Fin (n+n) → ℤ)) (φ : GL (Fin n) ℚ) : Prop :=
  (integerSpan A : Set (Fin (n+n) → ℚ)) =
    Set.range (fun x => Fin.append x (φ.val *ᵥ x))

/-- Applying Cramér to the two projections bounds a denominator of φ and a
possibly different denominator of φ⁻¹ by the same height. -/
theorem graph_denominators {A : Set (Fin (n+n) → ℤ)} {φ : GL (Fin n) ℚ}
    (hs : SpansGraph A φ) {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω) :
    ∃ (q r : ℕ) (B C : Mat n ℤ), 0 < q ∧ 0 < r ∧
      (q : ℝ) ≤ (Real.sqrt n * ω)^n ∧ (r : ℝ) ≤ (Real.sqrt n * ω)^n ∧
      (q : ℚ) • φ.val = (Int.castRingHom ℚ).mapMatrix B ∧
      (r : ℚ) • φ⁻¹.val = (Int.castRingHom ℚ).mapMatrix C := by
  let p (v : integerSpan A) := v.val ∘ Fin.castAdd n
  let d (v : integerSpan A) := v.val ∘ Fin.natAdd n
  have mem (x : Fin n → ℚ) : Fin.append x (φ.val *ᵥ x) ∈ integerSpan A :=
    (Set.ext_iff.mp hs _).2 ⟨x, rfl⟩
  let v (x : Fin n → ℚ) : integerSpan A := ⟨_, mem x⟩
  have hp (x) : p (v x) = x := funext (Fin.append_left _ _)
  have hd (x) : d (v x) = φ.val *ᵥ x := funext (Fin.append_right _ _)
  have hv : Function.Surjective v := by
    intro w
    obtain ⟨x, hx⟩ := (Set.ext_iff.mp hs _).1 w.property
    exact ⟨x, Subtype.ext hx⟩
  have hpb : Function.Bijective p :=
    ⟨fun a b h => by
      obtain ⟨x,rfl⟩ := hv a
      obtain ⟨y,rfl⟩ := hv b
      simpa only [hp] using congrArg v h, fun x => ⟨v x, hp x⟩⟩
  have hrel (w) : d w = φ.val *ᵥ p w := by
    obtain ⟨x,rfl⟩ := hv w
    rw [hd, hp]
  have hback (w) : p w = φ⁻¹.val *ᵥ d w := by rw [hrel, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hdb : Function.Bijective d := by
    constructor
    · intro a b h
      apply hpb.1
      rw [hback a, hback b, h]
    · intro x
      exact ⟨v (φ⁻¹.val *ᵥ x), by rw [hd, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  obtain ⟨q,B,hq,hqb,hB⟩ := clear_projection A _ _ hω hA φ.val hpb hrel
  obtain ⟨r,C,hr,hrb,hC⟩ := clear_projection A _ _ hω hA φ⁻¹.val hdb hback
  exact ⟨q,r,B,C,hq,hr,hqb,hrb,hB,hC⟩

/-- The finite Hecke index in GL(n,ℚ), with a sharper constant obtained by
using level qr for the two projected denominators. -/
theorem heckeIndex_of_graph (L : LieLattice n) (J : Fin n → ℝ)
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hΓ : Index L J Γ s)
    {φ : GL (Fin n) ℚ} (hφ : φ ∈ rationalAut L J)
    {A : Set (Fin (n+n) → ℤ)} (hs : SpansGraph A φ)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω) :
    0 < heckeIndex Γ φ ∧
      (heckeIndex Γ φ : ℝ) ≤ s * ((n : ℝ)^n * ω^(2*n))^(n^2) := by
  obtain ⟨q,r,B,C,hq,hr,hqb,hrb,hB,hC⟩ := graph_denominators hs hω hA
  obtain ⟨hpos, hle⟩ := heckeIndex_of_denominators L J hΓ hφ hq hr hB hC
  have h := mul_le_mul hqb hrb (Nat.cast_nonneg r) (pow_nonneg (by positivity) n)
  have he : (Real.sqrt n * ω)^n * (Real.sqrt n * ω)^n = (n : ℝ)^n * ω^(2*n) := by
    rw [← sq, ← pow_mul, Nat.mul_comm n 2, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      mul_pow, ← pow_mul]
  rw [he] at h
  refine ⟨hpos, (by exact_mod_cast hle : (heckeIndex Γ φ : ℝ) ≤
    (s : ℝ) * ((q : ℝ) * r)^(n^2)).trans ?_⟩
  gcongr

/-- Proposition 2.6(1), equation (2.10), for the rational image of the given Γ. -/
theorem heckeIndex_paper_bound (L : LieLattice n) (J : Fin n → ℝ)
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hΓ : Index L J Γ s)
    {φ : GL (Fin n) ℚ} (hφ : φ ∈ rationalAut L J)
    {A : Set (Fin (n+n) → ℤ)} (hs : SpansGraph A φ)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω) :
    0 < heckeIndex Γ φ ∧
      (heckeIndex Γ φ : ℝ) ≤ s * (3 * (n : ℝ)^n * ω^(2*n))^(n^2) := by
  obtain ⟨hp,h⟩ := heckeIndex_of_graph L J hΓ hφ hs hω hA
  refine ⟨hp,h.trans ?_⟩
  gcongr
  linarith [show 0 ≤ (n : ℝ)^n by positivity]

end APZ.Hecke
