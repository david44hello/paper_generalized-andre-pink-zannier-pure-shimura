/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section
noncomputable section
namespace APZ.Segre
open MvPolynomial
variable {m r : ℕ} {K : Type} [Field K] [Algebra K ℂ]

/-- Vanishing on the entire nonzero ray, as in the projective cone definition. -/
def rayZeros {ι : Type} (F : Set (MvPolynomial ι K)) (x : ι → ℂ) : Prop :=
  ∀ P ∈ F, ∀ s : ℂ, s ≠ 0 → aeval (s • x) P = 0

def coordinates (x : Fin m → ℂ) (y : Fin r → ℂ) (ij : Fin m × Fin r) : ℂ :=
  x ij.1 * y ij.2

def fiberEquation (c : Fin r → K) (j₀ : Fin r) (ij : Fin m × Fin r) :
    MvPolynomial (Fin m × Fin r) K := X ij - C (c ij.2) * X (ij.1, j₀)

def fiberFamily (F : Set (MvPolynomial (Fin m) K)) (c : Fin r → K) (j₀ : Fin r) :=
  (rename (fun i => (i,j₀))) '' F ∪ Set.range (fiberEquation (m := m) c j₀)

/-- Lemma 3.5(1) in Segre coordinates: the equations are defined over the
coefficient field, preserve all nonzero ray evaluations, and have degree
bounded by the larger of the original degree and one. -/
theorem fiber_equations (F : Set (MvPolynomial (Fin m) K)) (δ : ℕ)
    (hF : ∀ P ∈ F, P.totalDegree ≤ δ) (c : Fin r → K) (j₀ : Fin r) (hc : c j₀ = 1) :
    (∀ Q ∈ fiberFamily F c j₀, Q.totalDegree ≤ max δ 1) ∧
    ∀ (x : Fin m → ℂ) (y : Fin r → ℂ), x ≠ 0 → y ≠ 0 →
      (rayZeros (fiberFamily F c j₀) (coordinates x y) ↔
       rayZeros F x ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ j, y j = t * algebraMap K ℂ (c j)) := by
  constructor
  · rintro Q (⟨P,hp,rfl⟩ | ⟨ij,rfl⟩)
    · exact (totalDegree_rename_le _ _).trans ((hF P hp).trans (le_max_left _ _))
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_X]
        exact le_max_right _ _
      · refine (totalDegree_mul _ _).trans ?_
        simp
  · intro x y hx hy
    have hx' : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
    obtain ⟨i, hi⟩ := hx'
    constructor
    · intro h
      have hprop (j : Fin r) : y j = y j₀ * algebraMap K ℂ (c j) := by
        have he := h (fiberEquation c j₀ (i,j)) (Or.inr ⟨_,rfl⟩) 1 one_ne_zero
        simp [fiberEquation, coordinates] at he
        apply mul_left_cancel₀ hi
        linear_combination he
      have ht : y j₀ ≠ 0 := by
        intro hz
        apply hy
        ext j
        simp [hprop j, hz]
      refine ⟨?_, y j₀, ht, hprop⟩
      intro P hP s hs
      have he := h (rename (fun i => (i,j₀)) P) (Or.inl ⟨P,hP,rfl⟩) (s / y j₀) (div_ne_zero hs ht)
      rw [aeval_rename] at he
      convert he using 2
      congr 1
      funext k
      change s * x k = (s / y j₀) * (x k * y j₀)
      field_simp
    · rintro ⟨hf,t,ht,hy'⟩ Q (⟨P,hP,rfl⟩ | ⟨⟨i,j⟩,rfl⟩) s hs
      · rw [aeval_rename]
        convert hf P hP (s * t) (mul_ne_zero hs ht) using 2
        congr 1
        funext k
        change s * (x k * y j₀) = (s * t) * x k
        rw [hy', hc, map_one, mul_one]
        ring
      · simp [fiberEquation, coordinates, hy', hc]
        ring
end APZ.Segre
