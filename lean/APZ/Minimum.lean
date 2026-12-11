/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Descent
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section
noncomputable section
namespace APZ
open PureShimura PureShimuraBounds
variable {n : ℕ}

private theorem integer_spanning_set (U : Submodule ℚ (Fin n → ℚ)) :
    ∃ (A : Set (Fin n → ℤ)) (k : ℕ), (∀ a ∈ A, ∀ j, (|a j| : ℝ) ≤ k) ∧
      Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A) = U := by
  classical
  let ι := Fin (Module.finrank ℚ U)
  let b := Module.finBasis ℚ U
  let t (i : ι) := (b i : Fin n → ℚ)
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : ι × Fin n => t p.1 p.2)
  choose z hz using hq
  let Z (i : ι) (j : Fin n) := z (i,j)
  let castZ (v : Fin n → ℤ) (j : Fin n) : ℚ := v j
  have hcast (i : ι) : castZ (Z i) = ((q.val : ℤ) : ℚ) • t i := by
    ext j
    simpa [castZ, Z, zsmul_eq_mul] using hz (i,j)
  have hqn : ((q.val : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero q
  obtain ⟨k, hk⟩ := (Set.finite_range (fun p : ι × Fin n => (z p).natAbs)).bddAbove
  refine ⟨Set.range Z, k, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩ j
    have h := hk (Set.mem_range_self (i,j))
    have hi : |z (i,j)| ≤ (k : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    change (|(z (i,j) : ℝ)|) ≤ k
    exact_mod_cast hi
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i,rfl⟩, rfl⟩
    change castZ (Z i) ∈ U
    rw [hcast]
    exact U.smul_mem _ (b i).prop
  · have hspan : Submodule.span ℚ (Set.range t) = U := by
      calc
        _ = Submodule.map U.subtype (Submodule.span ℚ (Set.range b)) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        _ = U := by rw [b.span_eq, Submodule.map_top, U.range_subtype]
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : castZ (Z i) ∈ Submodule.span ℚ (castZ '' Set.range Z) :=
      Submodule.subset_span ⟨_, Set.mem_range_self i, rfl⟩
    rw [hcast] at hm
    simpa [smul_smul, hqn] using (Submodule.smul_mem _ (((q.val : ℤ) : ℚ)⁻¹) hm)

theorem special_has_complexity {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {S : Set (Fin n → ℝ)} (hs : Special L J₀ Γ S) :
    ∃ k : ℕ, ComplexityAtMost L J₀ Γ k S := by
  obtain ⟨U, hbr, _, hS⟩ := hs
  obtain ⟨A, k, hA, hspan⟩ := integer_spanning_set U
  refine ⟨k, A, hA, ?_⟩
  dsimp only
  rw [hspan]
  exact ⟨hbr, hS⟩

private theorem special_of_complexity {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {S : Set (Fin n → ℝ)} {ω : ℝ}
    (hs : S.Nonempty) (hc : ComplexityAtMost L J₀ Γ ω S) : Special L J₀ Γ S := by
  obtain ⟨A, _, hb, rfl⟩ := hc
  obtain ⟨_, _, _, y, hy, _⟩ := hs
  exact ⟨_, hb, ⟨y,hy⟩, rfl⟩

/-- Equation (2.9), with attainment: the least integral complexity bound of
a special set is attained by a special lift and bounds every such lift below. -/
theorem special_complexity_minimum (L : LieLattice n) (J₀ : Fin n → ℝ)
    {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ) (S : Set (Fin n → ℝ))
    (hs : Special L J₀ Γ S) :
    ∃ k : ℕ, IsLeast {m : ℕ | ComplexityAtMost L J₀ Γ m S} k ∧
      IsLeast {m : ℕ | ∃ S', Special L J₀ Γ' S' ∧ saturate Γ S' = S ∧
        ComplexityAtMost L J₀ Γ' m S'} k := by
  classical
  let h := special_has_complexity hs
  let k := Nat.find h
  have hk : ComplexityAtMost L J₀ Γ k S := Nat.find_spec h
  have hmin : ∀ m : ℕ, ComplexityAtMost L J₀ Γ m S → k ≤ m := fun _ hm => Nat.find_min' h hm
  obtain ⟨S', hc, hS'⟩ := (complexity_lift_iff L J₀ hle S k).mp hk
  have hne : S.Nonempty := by
    obtain ⟨U, _, ⟨x,hx⟩, rfl⟩ := hs
    exact ⟨_, 1, Γ.one_mem, x, hx, rfl⟩
  rw [← hS'] at hne
  obtain ⟨_, _, _, y, hy, _⟩ := hne
  refine ⟨k, ⟨hk, fun m hm => hmin m hm⟩, ⟨⟨S', special_of_complexity ⟨y,hy⟩ hc, hS', hc⟩, ?_⟩⟩
  rintro m ⟨T, _, hT, hm⟩
  exact hmin m ((complexity_lift_iff L J₀ hle S m).mpr ⟨T, hm, hT⟩)

end APZ
