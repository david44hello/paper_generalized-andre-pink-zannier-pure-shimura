/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import APZ.Definitions
public import Mathlib.Algebra.Lie.Killing

@[expose] public section
noncomputable section
namespace APZ.PureShimura
open Matrix
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

/-- Coordinate space with the bracket specified by this lattice. -/
def Carrier (_L : LieLattice n) (R : Type) := Fin n → R

instance : AddCommGroup (Carrier L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance : Module K (Carrier L K) := inferInstanceAs (Module K (Fin n → K))
instance : FiniteDimensional K (Carrier L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def adjointLinear : (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun := adjointMatrix L K
  map_add' x y := by simp [adjointMatrix, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [adjointMatrix, mul_smul, Finset.smul_sum]

private abbrev C (i : Fin n) := (L.c i).map (Int.cast : ℤ → K)

omit [CharZero K] in
private theorem jac_cast (i j : Fin n) :
    C L K i * C L K j - C L K j * C L K i =
      ∑ k, ((L.c i k j : ℤ) : K) • C L K k := by
  ext a b
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M a b) (L.jac i j)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  simpa [C, Matrix.mul_apply, Matrix.sum_apply] using congrArg (Int.cast : ℤ → K) h

omit [CharZero K] in
theorem adjoint_bracket (x y : Fin n → K) :
    adjointMatrix L K (adjointMatrix L K x *ᵥ y) =
      adjointMatrix L K x * adjointMatrix L K y - adjointMatrix L K y * adjointMatrix L K x := by
  change adjointLinear L K ((∑ i, x i • C L K i) *ᵥ y) = _
  have hc (i : Fin n) : adjointLinear L K (C L K i *ᵥ y) =
      C L K i * adjointMatrix L K y - adjointMatrix L K y * C L K i := by
    simp only [adjointLinear, LinearMap.coe_mk, AddHom.coe_mk, adjointMatrix, Matrix.mulVec,
      dotProduct, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ k, (C L K i k j * y j) • C L K k) = y j • _
    rw [jac_cast L K i j, Finset.smul_sum]
    simp [C, smul_smul, mul_comm]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, map_smul, hc, smul_sub,
    Finset.sum_sub_distrib]
  change _ = (∑ i, x i • C L K i) * _ - _ * (∑ i, x i • C L K i)
  simp [Finset.sum_mul, Finset.mul_sum]

omit [CharZero K] in
theorem coordBracket_skew (x y : Fin n → K) :
    adjointMatrix L K x *ᵥ y = -(adjointMatrix L K y *ᵥ x) := by
  have entry (v w : Fin n → K) (a : Fin n) :
      (adjointMatrix L K v *ᵥ w) a = ∑ i, ∑ j, v i * ((L.c i a j : K) * w j) := by
    simp only [adjointMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  funext a
  change (adjointMatrix L K x *ᵥ y) a = -((adjointMatrix L K y *ᵥ x) a)
  rw [entry, entry, Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [L.alt j i a, Int.cast_neg]
  ring

omit [CharZero K] in
theorem coordinate_add_lie (x y z : Fin n → K) :
    adjointMatrix L K (x + y) *ᵥ z =
      adjointMatrix L K x *ᵥ z + adjointMatrix L K y *ᵥ z := by
  change adjointLinear L K (x + y) *ᵥ z = adjointLinear L K x *ᵥ z + adjointLinear L K y *ᵥ z
  rw [map_add, Matrix.add_mulVec]

omit [CharZero K] in
theorem coordinate_lie_add (x y z : Fin n → K) :
    adjointMatrix L K x *ᵥ (y + z) =
      adjointMatrix L K x *ᵥ y + adjointMatrix L K x *ᵥ z :=
  Matrix.mulVec_add _ _ _

theorem coordinate_lie_self (x : Fin n → K) :
    adjointMatrix L K x *ᵥ x = 0 := by
  funext i
  have hi : (adjointMatrix L K x *ᵥ x) i = -((adjointMatrix L K x *ᵥ x) i) :=
    congrFun (coordBracket_skew L K x x) i
  change (adjointMatrix L K x *ᵥ x) i = 0
  linear_combination (1 / 2 : K) * hi

omit [CharZero K] in
theorem coordinate_leibniz (x y z : Fin n → K) :
    adjointMatrix L K x *ᵥ (adjointMatrix L K y *ᵥ z) =
      adjointMatrix L K (adjointMatrix L K x *ᵥ y) *ᵥ z +
      adjointMatrix L K y *ᵥ (adjointMatrix L K x *ᵥ z) := by
  rw [adjoint_bracket, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

instance : LieRing (Carrier L K) where
  bracket x y := adjointMatrix L K x *ᵥ y
  add_lie := coordinate_add_lie L K
  lie_add := coordinate_lie_add L K
  lie_self := coordinate_lie_self L K
  leibniz_lie := coordinate_leibniz L K

instance : LieAlgebra K (Carrier L K) where
  lie_smul _ _ _ := Matrix.mulVec_smul _ _ _

theorem carrier_lie (x y : Carrier L K) :
    ⁅x,y⁆ = (adjointMatrix L K x *ᵥ y : Fin n → K) := rfl

end APZ.PureShimura
