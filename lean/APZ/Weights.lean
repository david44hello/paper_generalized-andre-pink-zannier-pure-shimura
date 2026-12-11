/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.FormDescent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace APZ
open PureShimura MvPolynomial
variable {n r : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

theorem constant_weight_zero (c : ℂ) : IsForm L J₀ Γ 0 (fun _ => c) :=
  ⟨analyticOn_const, by simp, by simp, ⟨‖c‖^2, by simp⟩⟩

private theorem power_form {f : FrameMatrix L J₀ → ℂ} (hf : IsForm L J₀ Γ k f) (m : ℕ) :
    IsForm L J₀ Γ (k*m) (fun B => f B ^ m) := by
  induction m with
  | zero => simpa using (IsForm.one_form (L := L) (J₀ := J₀) (Γ := Γ))
  | succ m ih => simpa [pow_succ, Nat.mul_succ] using ih.mul hf

private theorem degree_product {ι : Type} (s : Finset ι) (w : ι → ℕ)
    (f : ι → FrameMatrix L J₀ → ℂ) (hf : ∀ i ∈ s, IsForm L J₀ Γ (w i) (f i)) :
    IsForm L J₀ Γ (∑ i ∈ s, w i) (fun B => ∏ i ∈ s, f i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsForm.one_form (L := L) (J₀ := J₀) (Γ := Γ))
  | insert i s hi ih =>
    simpa [hi] using (hf i (by simp)).mul (ih fun j hj => hf j (by simp [hj]))

/-- A homogeneous expression of degree m in weight-k forms has weight k*m,
including the analytic and bounded Petersson-norm conditions. -/
theorem homogeneous_evaluation_form (θ : Fin r → FrameMatrix L J₀ → ℂ)
    (hθ : ∀ i, IsForm L J₀ Γ k (θ i)) (p : MvPolynomial (Fin r) ℂ) {m : ℕ}
    (hp : p.IsHomogeneous m) :
    IsForm L J₀ Γ (k*m) (fun B => eval (θ · B) p) := by
  classical
  simp_rw [eval_eq]
  apply forms_sum
  intro d hd
  have he := hp.degree_eq_sum_deg_support hd
  have hprod := degree_product d.support (fun i => k*d i) (fun i B => θ i B ^ d i)
    (fun i _ => power_form (hθ i) (d i))
  rw [← Finset.mul_sum, ← he] at hprod
  simpa using (constant_weight_zero (L := L) (J₀ := J₀) (Γ := Γ) (p.coeff d)).mul hprod

private theorem homogeneous_scale (x : Fin r → ℂ) (s : ℂ) (p : MvPolynomial (Fin r) ℂ)
    {m : ℕ} (hp : p.IsHomogeneous m) : eval (s • x) p = s^m * eval x p := by
  classical
  simp only [eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hp.degree_eq_sum_deg_support hd]
  ring

/-- Homogenization of equations on a punctured cone, including constant terms.
No condition on the point or the total degree is needed. -/
theorem ray_vanishing_components (x : Fin r → ℂ) (p : MvPolynomial (Fin r) ℂ) :
    (∀ s : ℂ, s ≠ 0 → eval (s • x) p = 0) ↔
    ∀ m ≤ p.totalDegree, eval x (homogeneousComponent m p) = 0 := by
  classical
  let R : Polynomial ℂ := ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial i (eval x (homogeneousComponent i p))
  have hr (s : ℂ) : R.eval s = eval (s • x) p := by
    calc
      _ = ∑ i ∈ Finset.range (p.totalDegree+1), eval (s • x) (homogeneousComponent i p) := by
        simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        apply Finset.sum_congr rfl
        intro i _
        rw [homogeneous_scale _ _ _ (homogeneousComponent_isHomogeneous ..), mul_comm]
      _ = _ := by rw [← map_sum, sum_homogeneousComponent]
  constructor
  · intro h m hm
    have hR : R = 0 := R.eq_zero_of_infinite_isRoot <|
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun s hs =>
        (hr s).trans (h s hs.2)
    have hv := congrArg (fun q : Polynomial ℂ => q.coeff m) hR
    simpa [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.mem_range,
      Nat.lt_succ_of_le hm] using hv
  · intro h s _
    rw [← hr, show R = 0 by
      apply Finset.sum_eq_zero
      intro i hi
      simp [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]]
    simp
end APZ
