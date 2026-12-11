/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import APZ.Cartan
public import APZ.ProductIndex
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Simple rational ideals in the product index bounds -/

@[expose] public section
noncomputable section
namespace APZ.SimpleAtoms
open PureShimura PureShimuraBounds ProductIndex Matrix LieAlgebra
open scoped DirectSum Pointwise

section Dimension
variable (E : Type) [LieRing E] [LieAlgebra ℚ E]

private def bracketAlt : E [⋀^Fin 2]→ₗ[ℚ] E where
  toFun v := ⁅v 0, v 1⁆
  map_update_add' v i x y := by fin_cases i <;> simp [Function.update, add_lie, lie_add]
  map_update_smul' v i c x := by fin_cases i <;> simp [Function.update, smul_lie, lie_smul]
  map_eq_zero_of_eq' v i j h hn := by fin_cases i <;> fin_cases j <;> simp_all [lie_self]

/-- In a simple Lie algebra the bracket surjects from the second exterior power. -/
theorem three_le_finrank_of_simple [FiniteDimensional ℚ E] [IsSimple ℚ E] :
    3 ≤ Module.finrank ℚ E := by
  classical
  let f := exteriorPower.alternatingMapLinearEquiv (bracketAlt E)
  have hd : derivedSeries ℚ E 1 = ⊤ := by
    apply (IsSimple.eq_bot_or_eq_top (derivedSeries ℚ E 1)).resolve_left
    intro hz
    apply IsSimple.non_abelian (R := ℚ) (L := E)
    refine ⟨fun x y => ?_⟩
    have hm := (LieSubmodule.lie_mem_lie (I := (⊤ : LieIdeal ℚ E)) (N := ⊤)
      (x := x) (m := y) trivial trivial : ⁅x,y⁆ ∈ derivedSeries ℚ E 1)
    change ⁅(⊤ : LieIdeal ℚ E),⊤⁆ = ⊥ at hz
    rwa [hz, LieSubmodule.mem_bot] at hm
  have hr : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    have hb : (derivedSeries ℚ E 1).toSubmodule ≤ LinearMap.range f := by
      rw [show (derivedSeries ℚ E 1).toSubmodule = _ from coe_derivedSeries_one_eq ℚ E]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,rfl⟩
      refine ⟨exteriorPower.ιMulti ℚ 2 ![x,y], ?_⟩
      dsimp only [f]
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      rfl
    rw [hd] at hb
    exact hb
  have h := LinearMap.finrank_le_finrank_of_surjective (f := f) (LinearMap.range_eq_top.mp hr)
  rw [exteriorPower.finrank_eq] at h
  have hp : 0 < Module.finrank ℚ E := Module.finrank_pos_iff.mpr (IsSimple.nontrivial ℚ E)
  by_contra! hn
  interval_cases k : Module.finrank ℚ E <;> simp_all

abbrev Atom := {I : LieIdeal ℚ E // IsAtom I}

local instance : DecidableEq (Atom E) := Classical.decEq _

variable [IsSemisimple ℚ E]
theorem atoms_internal : DirectSum.IsInternal (fun a : Atom E => a.val.toSubmodule) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact LieSubmodule.iSupIndep_toSubmodule.mpr
      ((sSupIndep_iff _).mp (IsSemisimple.sSupIndep_isAtom (R := ℚ) (L := E)))
  · apply (LieSubmodule.iSup_toSubmodule_eq_top (N := fun a : Atom E => a.val)).mpr
    exact (sSup_eq_iSup' {I : LieIdeal ℚ E | IsAtom I}).symm.trans IsSemisimple.sSup_atoms_eq_top

variable [FiniteDimensional ℚ E]
theorem atoms_finite : Finite (Atom E) :=
  (WellFoundedGT.finite_of_sSupIndep (IsSemisimple.sSupIndep_isAtom (R := ℚ) (L := E))).to_subtype

theorem atom_finrank (a : Atom E) : 3 ≤ Module.finrank ℚ a.val := by
  let _ := IsSemisimple.isSimple_of_isAtom a.val a.property
  exact three_le_finrank_of_simple a.val

theorem atomCount_le_finrank_div_three : Nat.card (Atom E) ≤ Module.finrank ℚ E / 3 := by
  classical
  let _ := atoms_finite E
  let _ := Fintype.ofFinite (Atom E)
  let p (a : Atom E) := a.val.toSubmodule
  have he := (LinearEquiv.ofBijective (DirectSum.coeLinearMap p) (atoms_internal E)).finrank_eq
  rw [Module.finrank_directSum] at he
  have h : ∑ _ : Atom E, (3 : ℕ) ≤ ∑ a : Atom E, Module.finrank ℚ (p a) :=
    Finset.sum_le_sum fun a _ => atom_finrank E a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he, ← Nat.card_eq_fintype_card] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr h

end Dimension

theorem periodPoint_atom_count {n : ℕ} {L : LieLattice n} {J : Fin n → ℝ}
    (hJ : J ∈ periodPoints L) : Nat.card (Atom (Carrier L ℚ)) ≤ n / 3 := by
  let _ := (cartan_structure hJ).2.1
  have hd : Module.finrank ℚ (Carrier L ℚ) = n := by
    change Module.finrank ℚ (Fin n → ℚ) = n
    simp
  exact (atomCount_le_finrank_div_three (Carrier L ℚ)).trans_eq (by rw [hd])

section RationalAction
variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)

def idealAction (g : autGroup L J) : LieIdeal ℚ (Carrier L ℚ) ≃o LieIdeal ℚ (Carrier L ℚ) where
  toFun I := I.comap (autToRatLieEquiv L J g).symm.toLieHom
  invFun I := I.comap (autToRatLieEquiv L J g).toLieHom
  left_inv I := by
    ext x
    change (autToRatLieEquiv L J g).symm (autToRatLieEquiv L J g x) ∈ I ↔ x ∈ I
    rw [LieEquiv.symm_apply_apply]
  right_inv I := by
    ext x
    change autToRatLieEquiv L J g ((autToRatLieEquiv L J g).symm x) ∈ I ↔ x ∈ I
    rw [LieEquiv.apply_symm_apply]
  map_rel_iff' {I T} := by
    constructor
    · intro h x hx
      have he : (autToRatLieEquiv L J g).symm (autToRatLieEquiv L J g x) = x :=
        (autToRatLieEquiv L J g).symm_apply_apply x
      have hx' : (autToRatLieEquiv L J g).symm (autToRatLieEquiv L J g x) ∈ I := he.symm ▸ hx
      have hh : (autToRatLieEquiv L J g).symm (autToRatLieEquiv L J g x) ∈ T := h hx'
      rwa [he] at hh
    · intro h x hx
      exact h hx

def atomPerm : autGroup L J →* Equiv.Perm (Atom (Carrier L ℚ)) where
  toFun g :=
    { toFun := fun a => ⟨idealAction L J g a.val, ((idealAction L J g).isAtom_iff _).mpr a.property⟩
      invFun := fun a => ⟨(idealAction L J g).symm a.val, ((idealAction L J g).symm.isAtom_iff _).mpr a.property⟩
      left_inv := fun a => Subtype.ext ((idealAction L J g).symm_apply_apply a.val)
      right_inv := fun a => Subtype.ext ((idealAction L J g).apply_symm_apply a.val) }
  map_one' := by
    ext a : 1
    apply Subtype.ext
    ext x
    change (autToRatLieEquiv L J 1).symm x ∈ a.val ↔ x ∈ a.val
    rw [autToRatLieEquiv_one]
    rfl
  map_mul' g t := by
    ext a : 1
    apply Subtype.ext
    ext x
    change (autToRatLieEquiv L J (g*t)).symm x ∈ a.val ↔
      (autToRatLieEquiv L J t).symm ((autToRatLieEquiv L J g).symm x) ∈ a.val
    rw [autToRatLieEquiv_mul]
    rfl

/-- The subset of the atom labels which belongs to a given ideal. -/
def atomsBelow (I : LieIdeal ℚ (Carrier L ℚ)) : Set (Atom (Carrier L ℚ)) := {a | a.val ≤ I}

theorem atomsBelow_injective [IsSemisimple ℚ (Carrier L ℚ)] : Function.Injective (atomsBelow L) := by
  intro I T he
  apply eq_iff_atom_le_iff.mpr
  intro a ha
  exact Set.ext_iff.mp he ⟨a,ha⟩

theorem image_atomsBelow (g : autGroup L J) (I : LieIdeal ℚ (Carrier L ℚ)) :
    (atomPerm L J g) '' atomsBelow L I = atomsBelow L (idealAction L J g I) := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (idealAction L J g).monotone hb
  · intro ha
    let b := (atomPerm L J g).symm a
    have he : atomPerm L J g b = a := (atomPerm L J g).apply_symm_apply a
    refine ⟨b, ?_, he⟩
    rw [← he] at ha
    exact (idealAction L J g).le_iff_le.mp ha

theorem fixes_ideal_iff_fixes_atoms [IsSemisimple ℚ (Carrier L ℚ)] (g : autGroup L J)
    (I : LieIdeal ℚ (Carrier L ℚ)) :
    idealAction L J g I = I ↔ (atomPerm L J g) '' atomsBelow L I = atomsBelow L I := by
  rw [image_atomsBelow]
  exact (atomsBelow_injective L).eq_iff.symm

theorem mapsTo_of_fixed {g : autGroup L J} {I : LieIdeal ℚ (Carrier L ℚ)}
    (hf : idealAction L J g I = I) : Set.MapsTo (autToRatLieEquiv L J g) I I := by
  intro x hx
  rw [← hf]
  change (autToRatLieEquiv L J g).symm (autToRatLieEquiv L J g x) ∈ I
  rwa [LieEquiv.symm_apply_apply]

end RationalAction

section Product
variable {m N : ℕ} {d : Fin m → ℕ} (e : BlockCoord d ≃ Fin N) (F : ∀ a, LieLattice (d a))
variable (J : Fin N → ℝ)

/-- The factorial bound using the actual number of simple rational ideals. -/
theorem productIndex_atom_factorial (hJ : J ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J a) (Γ a) (s a)) :
    Index (directSum e F) J (productGroup e Γ) ((Nat.card (Atom (Carrier (directSum e F) ℚ))).factorial * ∏ a, s a) := by
  classical
  let L := directSum e F
  let E := Carrier L ℚ
  let _ : IsSemisimple ℚ E := (cartan_structure hJ).2.1
  let _ := atoms_finite E
  let _ := Fintype.ofFinite (Atom E)
  let p := atomPerm L J
  have hk (g : autGroup L J) (hg : g ∈ p.ker) :
      g.val ∈ productGroup e (fun a => autGroup (F a) (part e J a)) := by
    have h1 : p g = 1 := MonoidHom.mem_ker.mp hg
    apply (mem_productAut_iff_preserves_summands e F J hJ g).mpr
    intro a
    apply mapsTo_of_fixed
    apply (fixes_ideal_iff_fixes_atoms L J g _).mpr
    change p g '' _ = _
    rw [h1]
    exact Set.image_id _
  simpa only [Nat.card_eq_fintype_card] using index_product_of_permutation e F J hJ hΓ p hk

/-- Proposition 2.3(2), the printed rank-only factorial bound. -/
theorem productIndex_factorial (hJ : J ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J a) (Γ a) (s a)) :
    Index (directSum e F) J (productGroup e Γ) ((N / 3).factorial * ∏ a, s a) := by
  obtain ⟨ha,T,hT,ht⟩ := productIndex_atom_factorial e F J hJ hΓ
  exact ⟨ha,T,hT.trans (Nat.mul_le_mul_right _
    (Nat.factorial_le (periodPoint_atom_count hJ))),ht⟩

/-- Projection onto one original rational Lie algebra. -/
def factorProj (a : Fin m) : Carrier (directSum e F) ℚ →ₗ⁅ℚ⁆ Carrier (F a) ℚ where
  toFun x := part e x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by
    change Fin N → ℚ at x y
    change part e (adjointMatrix (directSum e F) ℚ x *ᵥ y) a = _
    exact (congrArg (fun A => part e (A *ᵥ y) a) (adjointMatrix_directSum e F ℚ x)).trans
      (blocks_mulVec e _ _ a)

/-- Extending by zero identifies the complete ideal lattice of a factor with
the interval of ambient ideals supported on its coordinates. -/
def factorIdealOrderIso (a : Fin m) :
    LieIdeal ℚ (Carrier (F a) ℚ) ≃o Set.Iic (ratSummand e F a) := by
  let B := ratSummand e F a
  let q := factorProj e F a
  let u := ratSummandEquiv e F a
  let i := B.incl.comp u.symm.toLieHom
  have qi (v : Carrier (F a) ℚ) : q (i v) = v := u.apply_symm_apply v
  have iq (v : B) : i (q v.val) = v.val := congrArg Subtype.val (u.symm_apply_apply v)
  let push (I : LieIdeal ℚ (Carrier (F a) ℚ)) : Set.Iic B :=
    ⟨I.comap q ⊓ B, by intro x hx; exact hx.2⟩
  let pull (T : Set.Iic B) : LieIdeal ℚ (Carrier (F a) ℚ) := T.val.comap i
  have leftInv : Function.LeftInverse pull push := by
    intro I
    ext v
    change (q (i v) ∈ I ∧ i v ∈ B) ↔ v ∈ I
    rw [qi]
    exact and_iff_left (u.symm v).property
  have rightInv : Function.RightInverse pull push := by
    intro T
    apply Subtype.ext
    ext v
    change (i (q v) ∈ T.val ∧ v ∈ B) ↔ v ∈ T.val
    constructor
    · rintro ⟨hv,hb⟩
      rwa [iq ⟨v,hb⟩] at hv
    · intro hv
      have hb := T.property hv
      exact ⟨(iq ⟨v,hb⟩).symm ▸ hv, hb⟩
  refine { toEquiv := ⟨push, pull, leftInv, rightInv⟩, map_rel_iff' := ?_ }
  intro I T
  change (I.comap q ⊓ B ≤ T.comap q ⊓ B) ↔ I ≤ T
  constructor
  · intro h v hv
    have hv' : i v ∈ I.comap q ⊓ B := by
      refine ⟨?_, (u.symm v).property⟩
      change q (i v) ∈ I
      rwa [qi]
    have hmem : q (i v) ∈ T := (h hv').1
    rwa [qi] at hmem
  · intro h
    exact inf_le_inf_right _ (LieIdeal.comap_mono h)

/-- The number of simple atom labels below a block is intrinsic to that factor. -/
theorem ncard_atomsBelow_summand (a : Fin m) :
    (atomsBelow (directSum e F) (ratSummand e F a)).ncard = Nat.card (Atom (Carrier (F a) ℚ)) := by
  let eI := factorIdealOrderIso e F a
  let f : Atom (Carrier (F a) ℚ) ≃ (atomsBelow (directSum e F) (ratSummand e F a)) := {
    toFun := fun z => ⟨⟨(eI z.val).val, ((eI.isAtom_iff _).mpr z.property).of_isAtom_coe_Iic⟩,
      (eI z.val).property⟩
    invFun := fun z => ⟨eI.symm ⟨z.val.val, z.property⟩,
      (eI.symm.isAtom_iff _).mpr (z.val.property.Iic z.property)⟩
    left_inv := fun z => Subtype.ext (eI.symm_apply_apply z.val)
    right_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun w : Set.Iic (ratSummand e F a) => w.val)
        (eI.apply_symm_apply ⟨z.val.val,z.property⟩) }
  exact (Nat.card_congr f).symm

/-- Each simple ideal has exactly one supporting block. -/
theorem atom_unique_summand (hJ : J ∈ periodPoints (directSum e F))
    (z : Atom (Carrier (directSum e F) ℚ)) : ∃! a, z.val ≤ ratSummand e F a := by
  classical
  let _ := (cartan_structure hJ).2.1
  have hu {a b} (ha : z.val ≤ ratSummand e F a) (hb : z.val ≤ ratSummand e F b) : a = b := by
    by_contra hn
    exact z.property.1 (eq_bot_iff.mpr ((le_inf ha hb).trans (disjoint_ratSummand e F hn).le_bot))
  suffices he : ∃ a, z.val ≤ ratSummand e F a by
    obtain ⟨a,ha⟩ := he
    exact ⟨a,ha,fun b hb => hu hb ha⟩
  by_contra! hn
  have hd : Disjoint z.val (Finset.univ.sup (ratSummand e F)) := by
    apply Finset.disjoint_sup_right.mpr
    intro a _
    apply disjoint_iff.mpr
    apply (z.property.le_iff.mp inf_le_left).resolve_right
    intro he
    exact hn a (he.symm.le.trans inf_le_right)
  have ht : Finset.univ.sup (ratSummand e F) = ⊤ := by
    simpa [Finset.sup_eq_iSup] using iSup_ratSummand_eq_top e F
  exact z.property.1 (by simpa [ht] using hd)

/-- The atom counts add exactly across rational direct summands. -/
theorem atomCount_directSum (hJ : J ∈ periodPoints (directSum e F)) :
    Nat.card (Atom (Carrier (directSum e F) ℚ)) = ∑ a, Nat.card (Atom (Carrier (F a) ℚ)) := by
  classical
  let L := directSum e F
  let _ : IsSemisimple ℚ (Carrier L ℚ) := (cartan_structure hJ).2.1
  let _ := atoms_finite (Carrier L ℚ)
  let S (a : Fin m) := atomsBelow L (ratSummand e F a)
  let f (z : Σ a, S a) : Atom (Carrier L ℚ) := z.2.val
  have hi : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    change x.val = y.val at he
    have hy : x.val.val ≤ ratSummand e F b := he.symm ▸ y.property
    have hab := (atom_unique_summand e F J hJ x.val).unique x.property hy
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext he)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨a,ha,-⟩ := atom_unique_summand e F J hJ z
    exact ⟨⟨a,⟨z,ha⟩⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_sigma]
  exact Finset.sum_congr rfl fun a _ => ncard_atomsBelow_summand e F a

end Product
section Binary
variable {N : ℕ} {d : Fin 2 → ℕ} (e : BlockCoord d ≃ Fin N) (F : ∀ a, LieLattice (d a))
variable (J : Fin N → ℝ)

/-- Exact subset-orbit bound for two summands, with the actual ideal labels. -/
theorem productIndex_binomial (hJ : J ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin 2 → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J a) (Γ a) (s a)) :
    Index (directSum e F) J (productGroup e Γ)
      ((Nat.card (Atom (Carrier (directSum e F) ℚ))).choose
        (atomsBelow (directSum e F) (ratSummand e F 0)).ncard * ∏ a, s a) := by
  classical
  let L := directSum e F
  let E := Carrier L ℚ
  let G := autGroup L J
  let _ : IsSemisimple ℚ E := (cartan_structure hJ).2.1
  let _ := atoms_finite E
  let _ := Fintype.ofFinite (Atom E)
  let _ : MulAction G (Atom E) := MulAction.compHom _ (atomPerm L J)
  let S := (atomsBelow L (ratSummand e F 0)).toFinset
  have hfix (g : G) (hg : g • S = S) :
      g.val ∈ productGroup e (fun a => autGroup (F a) (part e J a)) := by
    have hh := congrArg (fun t : Finset (Atom E) => (t : Set (Atom E))) hg
    rw [Finset.coe_smul_finset] at hh
    have h0 : idealAction L J g (ratSummand e F 0) = ratSummand e F 0 := by
      apply (fixes_ideal_iff_fixes_atoms L J g _).mpr
      change (atomPerm L J g) '' (S : Set (Atom E)) = S at hh
      simpa [S] using hh
    apply (mem_productAut_iff_preserves_summands e F J hJ g).mpr
    intro a
    apply mapsTo_of_fixed
    fin_cases a
    · exact h0
    · have hc := (idealAction L J g).isCompl_iff.mp (isCompl_ratSummand_pair e F)
      rw [h0] at hc
      exact hc.right_unique (isCompl_ratSummand_pair e F)
  simpa only [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card', S, L, E] using
    (index_product_of_subset_action e F J hJ hΓ S hfix)

end Binary

section Square
variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)

/-- The central binomial coefficient for the actual double, in terms of the
number of simple ideals of the single rational Lie algebra. -/
theorem square_index_central_binomial (hJ : J ∈ periodPoints L)
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hΓ : Index L J Γ s) :
    let r := Nat.card (Atom (Carrier L ℚ))
    Index (squareLattice L) (squarePoint J) (squareGroup Γ) ((2*r).choose r * s^2) := by
  let e := squareCoords n
  let F := fun _ : Fin 2 => L
  have h := productIndex_binomial e F (squarePoint J) (square_periodPoints L J hJ)
    (Γ := fun _ => Γ) (s := fun _ => s) (fun a => by simpa [e, F, squarePoint] using hΓ)
  rw [atomCount_directSum e F (squarePoint J) (square_periodPoints L J hJ),
    ncard_atomsBelow_summand] at h
  simpa [e, F, Fin.sum_univ_two, two_mul, sq] using h

/-- Lemma 3.3(1), including the printed level-three square index parameter. -/
theorem square_level_three_index (hJ : J ∈ periodPoints L) {Γ : Subgroup (GL (Fin n) ℤ)}
    {s : ℕ} (hs : Small L s) (hΓ : Index L J Γ s) :
    let s' := max s (s * 3 ^ (s^2))
    Index (squareLattice L) (squarePoint J) (squareGroup (Γ ⊓ congruenceSubgroup L J 3))
      (max (2*s) (2^s * s'^2)) := by
  let _ := (cartan_structure hJ).2.1
  let r := Nat.card (Atom (Carrier L ℚ))
  have hdim : Module.finrank ℚ (Carrier L ℚ) = n := by change Module.finrank ℚ (Fin n → ℚ) = n; simp
  have hr := atomCount_le_finrank_div_three (Carrier L ℚ)
  rw [hdim] at hr
  have ht : 2*r ≤ s := by dsimp [r]; have := hs.1; omega
  obtain ⟨ha,T,hT,ht'⟩ := square_index_central_binomial L J hJ (index_level_three L J hs hΓ)
  exact ⟨ha,T,hT.trans ((Nat.mul_le_mul_right _
    ((Nat.choose_le_two_pow (2*r) r).trans (Nat.pow_le_pow_right (by decide) ht))).trans
      (le_max_right ..)), ht'⟩

end Square
end APZ.SimpleAtoms
