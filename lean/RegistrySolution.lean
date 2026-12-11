/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
public import APZ.LieBridge
public import APZ.Cartan
public import APZ.Descent
public import APZ.Minimum
public import APZ.DomainRank
public import APZ.CMPoint
public import APZ.Frames
public import APZ.FormDescent
public import APZ.ProductIndex
public import APZ.Lattice
public import APZ.Hadamard
public import APZ.Isogeny
public import APZ.Degrees
public import APZ.Segre
public import APZ.SL2
public import APZ.Eigenframes
public import APZ.MumfordTate
public import APZ.Weights
public import APZ.Hecke
public import APZ.SimpleAtoms

@[expose] public section
noncomputable section

namespace APZ.Hecke
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}
theorem hecke_graph_index_bound (L : LieLattice n) (J : Fin n → ℝ)
    {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ} (hΓ : Index L J Γ s)
    {φ : GL (Fin n) ℚ} (hbr : ∀ x, φ.val * adjointMatrix L ℚ x = adjointMatrix L ℚ (φ.val *ᵥ x) * φ.val)
    (hdom : realAction φ '' hermitianDomain L J = hermitianDomain L J)
    {A : Set (Fin (n+n) → ℤ)} (hs : SpansGraph A φ)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω) :
    0 < heckeIndex Γ φ ∧
      (heckeIndex Γ φ : ℝ) ≤ s * (3 * (n : ℝ)^n * ω^(2*n))^(n^2) := by
  exact heckeIndex_paper_bound L J hΓ ⟨hbr,hdom⟩ hs hω hA
end APZ.Hecke

namespace APZ
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}
theorem sl2_period_exists :
    ∃ (L : LieLattice 3) (J₀ : Fin 3 → ℝ), Small L 3 ∧
      J₀ ∈ periodPoints L ∧ complexDimension L J₀ = 1 := by
  exact ⟨SL2.lattice, SL2.basepoint, SL2.small_period_witness⟩
end APZ
