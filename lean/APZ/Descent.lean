/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions

@[expose] public section
noncomputable section
namespace APZ
open Matrix PureShimura PureShimuraBounds
variable {n : ℕ}

/-- The full inverse image in the domain of the image of a set in the quotient. -/
def saturate (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ γ ∈ Γ, ∃ y ∈ W, x = arithmeticAction γ y}

private theorem action_mul (g h : GL (Fin n) ℤ) (x : Fin n → ℝ) :
    arithmeticAction (g * h) x = arithmeticAction g (arithmeticAction h x) := by
  unfold arithmeticAction
  change (((g.val * h.val).map (Int.castRingHom ℝ)) *ᵥ x) = _
  rw [Matrix.map_mul, Matrix.mulVec_mulVec]
  rfl

private theorem action_one (x : Fin n → ℝ) : arithmeticAction 1 x = x := by
  unfold arithmeticAction
  change (((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) *ᵥ x) = _
  simp

theorem saturate_twice {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ)
    (W : Set (Fin n → ℝ)) : saturate Γ (saturate Γ' W) = saturate Γ W := by
  ext x
  constructor
  · rintro ⟨g, hg, _, ⟨h, hh, y, hy, rfl⟩, rfl⟩
    exact ⟨g * h, Γ.mul_mem hg (hle hh), y, hy, (action_mul g h y).symm⟩
  · rintro ⟨g, hg, y, hy, rfl⟩
    exact ⟨g, hg, y, ⟨1, Γ'.one_mem, y, hy, (action_one y).symm⟩, rfl⟩

/-- Proposition 2.5(1), the special-set equivalence. -/
theorem special_lift_iff (L : LieLattice n) (J₀ : Fin n → ℝ)
    {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ) (S : Set (Fin n → ℝ)) :
    Special L J₀ Γ S ↔ ∃ S', Special L J₀ Γ' S' ∧ saturate Γ S' = S := by
  constructor
  · rintro ⟨U, hb, hne, rfl⟩
    exact ⟨saturate Γ' (domain L J₀ U), ⟨U, hb, hne, rfl⟩, saturate_twice hle _⟩
  · rintro ⟨_, ⟨U, hb, hne, rfl⟩, rfl⟩
    exact ⟨U, hb, hne, saturate_twice hle _⟩

/-- Proposition 2.5(2), equation (2.9), in its threshold form for every real bound. -/
theorem complexity_lift_iff (L : LieLattice n) (J₀ : Fin n → ℝ)
    {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ) (S : Set (Fin n → ℝ)) (ω : ℝ) :
    ComplexityAtMost L J₀ Γ ω S ↔
      ∃ S', ComplexityAtMost L J₀ Γ' ω S' ∧ saturate Γ S' = S := by
  constructor
  · rintro ⟨A, ha, hb, rfl⟩
    exact ⟨_, ⟨A, ha, hb, rfl⟩, saturate_twice hle _⟩
  · rintro ⟨_, ⟨A, ha, hb, rfl⟩, rfl⟩
    exact ⟨A, ha, hb, saturate_twice hle _⟩

end APZ
