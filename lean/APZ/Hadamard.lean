/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Determinant height bounds for Proposition 2.6. The column bounds may differ. -/
public section

namespace APZ

open Matrix
open scoped BigOperators

theorem abs_det_le_prod_columnHeights {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j) (h : ∀ i j, |(A i j : ℝ)| ≤ b j) :
    |(A.det : ℝ)| ≤ ∏ j, (Real.sqrt r * b j) := by
  classical
  let e := EuclideanSpace.basisFun (Fin r) ℝ
  let v (j : Fin r) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 (fun i => (A i j : ℝ))
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r) := ⟨by simp⟩
  have hm : e.toBasis.toMatrix v = A.map (fun a => (a : ℝ)) := by
    ext i j
    rfl
  have hd := e.toBasis.orientation.abs_volumeForm_apply_le v
  rw [e.toBasis.orientation.volumeForm_robust e rfl, Module.Basis.det_apply, hm,
    ← Int.cast_det] at hd
  refine hd.trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hb _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ i, (v j i) ^ 2 ≤ ∑ _i : Fin r, b j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa [v, sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (h i j) 2)
    _ = _ := by simp

theorem abs_det_le_height {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, |(A i j : ℝ)| ≤ B) :
    |(A.det : ℝ)| ≤ (Real.sqrt r * B) ^ r := by
  simpa using abs_det_le_prod_columnHeights A (fun _ => hB) h

end APZ
