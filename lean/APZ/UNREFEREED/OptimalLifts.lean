/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.UNREFEREED.Inputs
public import APZ.Minimum

@[expose] public section
noncomputable section
namespace APZ.Companion
open PureShimura PureShimuraBounds
variable {n r : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ Γ' : Subgroup (GL (Fin n) ℤ)} {θ : Fin r → FrameMatrix L J₀ → ℂ}

/-- A conditional consequence of the arbitrary-model standing input.
In the same coordinates, each optimal member has a least special closure
and a special lift at the stated model-height bound, for any subgroup. -/
theorem optimal_closure_bounded_lift (H : AnyModelBounds)
    {M s : ℕ} (hJ : J₀ ∈ periodPoints L) (hsmall : Small L s)
    (hM : 0 < M) (h3 : 3 ∣ M) (hMs : M ≤ s) (hindex : Index L J₀ Γ s)
    (hle : Γ' ≤ Γ) {ζ : ℂ}
    (hmodel : ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ) :
    ∃ ξ : ℂ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
      ∀ V, Closed L J₀ Γ V → ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
        0 < e → FinitelyGeneratedOfDegree D K → ξ ∈ K → CutOutOverField L J₀ θ K δ V →
        let κ := ackermannBound (ackermannBound s)
        let C := towerBound n κ
        {W | Optimal L J₀ Γ V W}.Finite ∧
          ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ C δ e * (D : ℝ) ^ (1 / (e : ℝ)) ∧
          ∀ W, Optimal L J₀ Γ V W → ∃ S S',
            IsLeast {T | Special L J₀ Γ T ∧ W ⊆ T} S ∧ Special L J₀ Γ' S' ∧
              saturate Γ S' = S ∧ ComplexityAtMost L J₀ Γ' ((C δ 1 * D : ℝ) ^ κ) S' := by
  obtain ⟨ξ, hx, hbound, _⟩ := H n L J₀ M s hJ hsmall hM h3 hMs Γ hindex r θ ζ hmodel
  refine ⟨ξ, hx, ?_⟩
  intro V hv δ D e K he hdeg hξ hcut
  obtain ⟨hfin, hcard, hall⟩ := (hbound V hv).2 δ D e K he hdeg hξ hcut
  refine ⟨hfin, hcard, ?_⟩
  intro W hw
  obtain ⟨S, hleast, hcomplex⟩ := (hall W hw).2
  have hne : S.Nonempty := hw.1.2.1.mono hleast.1.2
  obtain ⟨S', hc, hSat⟩ := (complexity_lift_iff L J₀ hle S _).mp hcomplex
  obtain ⟨x, hx⟩ := hne
  rw [← hSat] at hx
  obtain ⟨_, _, y, hy, _⟩ := hx
  refine ⟨S, S', hleast, ?_, hSat, hc⟩
  obtain ⟨A, _, hb, hS'⟩ := hc
  rw [hS'] at hy
  obtain ⟨_, _, y', hy', _⟩ := hy
  exact ⟨_, hb, ⟨y',hy'⟩, hS'⟩
end APZ.Companion
