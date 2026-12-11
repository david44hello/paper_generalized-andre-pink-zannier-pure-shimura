/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.DomainRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace APZ.SL2
open Matrix PureShimura PureShimuraBounds

/-- Integer structure matrices in the ordered standard basis H, E, F. -/
def structureMatrix : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0,0,0; 0,2,0; 0,0,-2], !![0,0,1; -2,0,0; 0,0,0], !![0,-1,0; 0,0,0; 2,0,0]]

def lattice : LieLattice 3 where
  c := structureMatrix
  alt := by decide
  jac := by
    intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide

def basepoint : Fin 3 → ℝ := ![0, 1/2, -1/2]

private theorem adjoint_base :
    adjointMatrix lattice ℝ basepoint = !![0,1/2,1/2; -1,0,0; -1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [adjointMatrix, basepoint, lattice, structureMatrix, Fin.sum_univ_succ]

private theorem killing_base :
    killingMatrix lattice ℝ = !![8,0,0; 0,0,4; 0,4,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [killingMatrix, lattice, structureMatrix, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- A 3-small nonabelian integral datum with a rank-two adjoint and a one-dimensional domain. -/
theorem small_period_witness :
    Small lattice 3 ∧ basepoint ∈ periodPoints lattice ∧ complexDimension lattice basepoint = 1 := by
  have had : adjointMatrix lattice ℝ basepoint ^ 3 = -(adjointMatrix lattice ℝ basepoint) := by
    rw [adjoint_base]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hdiag : -(killingMatrix lattice ℝ * (1 + (2 : ℝ) • adjointMatrix lattice ℝ basepoint ^ 2)) =
      Matrix.diagonal (![8,4,4] : Fin 3 → ℝ) := by
    rw [killing_base, adjoint_base]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.diagonal, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hr := rank_trace_period had
  rw [adjoint_base] at hr
  norm_num [pow_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ] at hr
  refine ⟨⟨le_rfl, by decide⟩, ⟨had, hdiag ▸ Matrix.posDef_diagonal_iff.mpr ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · unfold complexDimension
    rw [adjoint_base]
    have hr' : (!![0,1/2,1/2; -1,0,0; -1,0,0] : Matrix (Fin 3) (Fin 3) ℝ).rank = 2 := by exact_mod_cast hr
    rw [hr']
end APZ.SL2
