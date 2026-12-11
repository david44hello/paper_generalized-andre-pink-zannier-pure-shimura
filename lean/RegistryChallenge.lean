/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Star.Real

/-!
# A determinant bound from the height of a conjugation graph

This comparison covers the matrix assertion of Proposition 2.6(3), equation (2.11).
The bounded integral generators of the full rational graph are given. The result
recovers a primitive representative with a bounded determinant. It concerns
neither the geometric interpretation nor the global conjecture or uniformity.
The other 46 results and the conditional companion lie outside this comparison.
-/

@[expose] public section
noncomputable section

namespace APZ.Isogeny
open Matrix
open scoped Matrix
abbrev Mat₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Mat₃ (R : Type*) := Matrix (Fin 3) (Fin 3) R
def sl₂ (x : Fin 3 → ℚ) : Mat₂ ℚ := !![x 0, x 1; x 2, -x 0]

def numerator (M : Mat₂ ℤ) : Mat₃ ℤ :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  !![a*d + b*c, -(a*c), b*d; -2*a*b, a^2, -b^2; 2*c*d, -c^2, d^2]

def phi (M : Mat₂ ℤ) : Mat₃ ℚ :=
  (M.det : ℚ)⁻¹ • (numerator M).map (Int.castRingHom ℚ)

def Primitive (M : Mat₂ ℤ) : Prop :=
  Finset.univ.gcd (fun ij : Fin 2 × Fin 2 => (M ij.1 ij.2).natAbs) = 1

def integralSpan (A : Set (Fin 6 → ℤ)) : Submodule ℚ (Fin 6 → ℚ) :=
  Submodule.span ℚ ((fun (a : Fin 6 → ℤ) i => (a i : ℚ)) '' A)

/-- Let g be rational of size 2 × 2 with positive determinant. In coordinates
(x, y, z) for the matrix with rows (x, y) and (z, −x), assume integer six-vectors
with coordinates bounded in absolute value by ω span the whole graph over ℚ of
conjugation by g on trace-zero matrices. Then g = tM with t rational and nonzero,
M integral with coprime entries, the same action and 0 < det M ≤ 3√3 ω³ < 6ω³. -/
theorem exists_primitive_isogeny_of_graph_span (g : Mat₂ ℚ) (hg : 0 < g.det)
    {A : Set (Fin 6 → ℤ)} {ω : ℝ} (hA : ∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω)
    (hspan : ∀ v, v ∈ integralSpan A ↔
      sl₂ (fun i : Fin 3 => v (i.natAdd 3)) =
        g * sl₂ (fun i : Fin 3 => v (i.castAdd 3)) * g⁻¹) :
    ∃ (M : Mat₂ ℤ) (t : ℚ), Primitive M ∧ 0 < M.det ∧ t ≠ 0 ∧
      g = t • M.map (Int.castRingHom ℚ) ∧
      (∀ x, sl₂ (phi M *ᵥ x) = g * sl₂ x * g⁻¹) ∧
      (M.det : ℝ) ≤ 3 * Real.sqrt 3 * ω ^ 3 ∧ 3 * Real.sqrt 3 * ω ^ 3 < 6 * ω ^ 3 := by
  sorry
end APZ.Isogeny
