/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace APZ

/-- Proposition 2.6(2), from a nonzero integral stabilizer of the period to the
bounded negative discriminant and an endomorphism of the elliptic lattice. -/
theorem cm_discriminant_transfer (a b c : ℤ) (τ μ : ℂ) (ω : ℝ)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hτ : 0 < τ.im)
    (he₁ : (a : ℂ) * τ + b = μ * τ) (he₂ : (c : ℂ) * τ - a = μ)
    (hb : |(b : ℝ)| ≤ ω) (hc : |(c : ℝ)| ≤ ω) :
    c ≠ 0 ∧ (c : ℂ) * τ ^ 2 - 2 * a * τ - b = 0 ∧
    4 * (a ^ 2 + b * c) < 0 ∧ |(4 * ((a : ℝ) ^ 2 + b * c))| ≤ 4 * ω ^ 2 ∧
    ∀ m n : ℤ, ∃ u v : ℤ,
      (c : ℂ) * τ * ((m : ℂ) * τ + n) = (u : ℂ) * τ + v := by
  have hq : (c : ℂ) * τ ^ 2 - 2 * a * τ - b = 0 := by
    rw [← he₂] at he₁
    linear_combination -he₁
  have hi := congrArg Complex.im hq
  have hr := congrArg Complex.re hq
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hi hr
  have hmid : (c : ℝ) * τ.re = a := by
    have hz : ((c : ℝ) * τ.re - a) * τ.im = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hτ.ne')
  have hcn : c ≠ 0 := by
    intro hz
    subst c
    simp at hmid
    have ha : a = 0 := by exact_mod_cast hmid.symm
    subst a
    simp at hq
    simp [hq] at hn
  have hd : (a : ℝ) ^ 2 + b * c = -((c : ℝ) * τ.im) ^ 2 := by
    linear_combination -(c : ℝ) * hr + ((c : ℝ) * τ.re - a) * hmid
  have hneg : 4 * ((a : ℝ) ^ 2 + b * c) < 0 := by
    rw [hd]
    have hnc : (c : ℝ) ≠ 0 := by exact_mod_cast hcn
    have hpos := sq_pos_of_ne_zero (mul_ne_zero hnc hτ.ne')
    linarith
  refine ⟨hcn, hq, by exact_mod_cast hneg, ?_, ?_⟩
  · have hprod := mul_le_mul hb hc (abs_nonneg (c : ℝ)) ((abs_nonneg _).trans hb)
    rw [← abs_mul] at hprod
    rw [abs_of_neg hneg]
    have hlow := neg_abs_le ((b : ℝ) * c)
    nlinarith [sq_nonneg (a : ℝ)]
  · intro m n
    refine ⟨2 * a * m + c * n, b * m, ?_⟩
    push_cast
    linear_combination (m : ℂ) * hq
end APZ
