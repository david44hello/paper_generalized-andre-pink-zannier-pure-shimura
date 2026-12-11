/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.UNREFEREED.Inputs
public import APZ.Weights

@[expose] public section
noncomputable section
namespace APZ.Companion
open PureShimura PureShimuraBounds MvPolynomial
variable {n r : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {θ : Fin r → FrameMatrix L J₀ → ℂ}

/-- The degree-to-weight step of Section 4 works also for nonhomogeneous
input polynomials and degree zero, because the equations vanish on entire rays. -/
theorem cutOutInWeight_of_cutOutOverField {k δ : ℕ} {K : Set ℂ} {V : Set (Fin n → ℝ)}
    (hθ : ∀ i, IsForm L J₀ Γ k (θ i)) (hV : CutOutOverField L J₀ θ K δ V) :
    CutOutInWeight L J₀ Γ (k*δ) V := by
  classical
  obtain ⟨G, hG, he⟩ := hV
  let f (p : MvPolynomial (Fin r) ℂ) (j : ℕ) (B : FrameMatrix L J₀) :=
    eval (θ · B) (homogeneousComponent j p)
  let T := {F | ∃ p ∈ G, ∃ j ≤ p.totalDegree, F = f p j}
  refine ⟨T, ?_, ?_⟩
  · rintro _ ⟨p,hp,j,hj,rfl⟩
    have hd : p.totalDegree ≤ δ := by exact_mod_cast (hG p hp).1
    exact ⟨k*j, Nat.mul_le_mul_left k (hj.trans hd), homogeneous_evaluation_form θ hθ _
      (homogeneousComponent_isHomogeneous ..)⟩
  · rw [he]
    ext J
    constructor
    · rintro ⟨hJ, hcone⟩
      refine ⟨hJ, ?_⟩
      rintro _ ⟨p,hp,j,hj,rfl⟩ B hB
      apply (ray_vanishing_components (θ · B) p).mp _ j hj
      intro s hs
      exact hcone p hp _ ⟨J, rfl, B, hB, s, hs, rfl⟩
    · rintro ⟨hJ, hf⟩
      refine ⟨hJ, ?_⟩
      rintro p hp _ ⟨J', hJJ, B, hB, s, hs, rfl⟩
      obtain rfl : J' = J := hJJ
      apply (ray_vanishing_components (θ · B) p).mpr _ s hs
      intro j hj
      exact hf (f p j) ⟨p,hp,j,hj,rfl⟩ B hB

/-- Conditional counting consequence for projective equations in given forms.
The geometric identification of APZ components with optimal subvarieties is
separate from this estimate. -/
theorem optimal_count_projective (H : EffectiveBound) {k δ s : ℕ} {K : Set ℂ}
    {V : Set (Fin n → ℝ)} (hJ : J₀ ∈ periodPoints L) (hs : Small L s)
    (hindex : Index L J₀ Γ s) (hθ : ∀ i, IsForm L J₀ Γ k (θ i))
    (hV : CutOutOverField L J₀ θ K δ V) :
    {W | Optimal L J₀ Γ V W}.Finite ∧
    {W | Optimal L J₀ Γ V W}.ncard ≤ ack 22 (k * δ + s + 1) := by
  have hw := cutOutInWeight_of_cutOutOverField hθ hV
  have hclosed : Closed L J₀ Γ V := by
    obtain ⟨T,ht,he⟩ := hw
    exact ⟨T, fun f hf => let ⟨m,_,hm⟩ := ht f hf; ⟨m, hm⟩, he⟩
  have ho := ((H n L J₀ Γ s hJ hs hindex) V hclosed).2 _ hw
  exact ⟨ho.1,ho.2.1⟩
end APZ.Companion
