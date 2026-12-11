/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.DomainRank
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace APZ
open Matrix PureShimura LinearMap Complex
variable {n d : ℕ}

/-- Spectral projection onto the +i eigenspace for a matrix satisfying the period cubic. -/
def plusProjector (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (-(C ^ 2) - I • C)

theorem plusProjector_eigen {C : Matrix (Fin n) (Fin n) ℂ} (hc : C ^ 3 = -C) :
    C * plusProjector C = I • plusProjector C := by
  rw [plusProjector, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul,
    ← pow_succ', hc, neg_neg, ← pow_two, smul_comm I (1 / 2 : ℂ)]
  congr 1
  rw [smul_sub, smul_neg,
    smul_smul, I_mul_I, neg_one_smul]
  abel

theorem plusProjector_fixes {C : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin d) ℂ}
    (hB : C * B = I • B) : plusProjector C * B = B := by
  have h2 : C ^ 2 * B = -B := by
    rw [pow_two, Matrix.mul_assoc, hB, Matrix.mul_smul, hB, smul_smul, I_mul_I, neg_one_smul]
  rw [plusProjector, Matrix.smul_mul, Matrix.sub_mul, Matrix.neg_mul, h2, neg_neg,
    Matrix.smul_mul, hB, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
    smul_smul]
  norm_num

/-- Taking the real part of the trace of the complex spectral projection gives
twice its complex rank equal to the real rank of the adjoint. -/
theorem twice_plus_rank {A : Matrix (Fin n) (Fin n) ℝ} (hc : A ^ 3 = -A) :
    2 * (plusProjector (A.map ofReal)).rank = A.rank := by
  let C := A.map ofReal
  let E := plusProjector C
  have hc' : C ^ 3 = -C := by
    change Complex.ofRealHom.mapMatrix A ^ 3 = -(Complex.ofRealHom.mapMatrix A)
    simpa only [map_pow, map_neg] using congrArg Complex.ofRealHom.mapMatrix hc
  have hE : IsIdempotentElem E.toLin' := by
    change E.toLin'.comp E.toLin' = E.toLin'
    rw [← Matrix.toLin'_mul, plusProjector_fixes (plusProjector_eigen hc')]
  have ht := hE.isProj_range.trace
  rw [Matrix.trace_toLin'_eq] at ht
  change (plusProjector C).trace = (E.rank : ℂ) at ht
  have hp : (-(C ^ 2)).trace = ((-(A ^ 2)).trace : ℂ) := by
    change _ = Complex.ofRealHom (-(A ^ 2)).trace
    rw [AddMonoidHom.map_trace Complex.ofRealHom]
    change _ = (Complex.ofRealHom.mapMatrix (-(A ^ 2))).trace
    simp only [map_neg, map_pow]
    rfl
  have hct : C.trace = (A.trace : ℂ) := (AddMonoidHom.map_trace Complex.ofRealHom A).symm
  rw [plusProjector, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hp, hct,
    ← rank_trace_period hc] at ht
  have hre := congrArg Complex.re ht
  norm_num [smul_eq_mul, Complex.mul_re] at hre
  change 2 * E.rank = A.rank
  exact_mod_cast (show (2 : ℝ) * E.rank = A.rank by linarith)

end APZ
