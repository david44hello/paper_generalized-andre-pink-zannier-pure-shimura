/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
namespace APZ
open Matrix PureShimura LinearMap
variable {n : ℕ}

/-- On an adjoint satisfying the period cubic, minus its square is the
projection onto its image. Its trace therefore computes the rank. -/
theorem rank_trace_period {A : Matrix (Fin n) (Fin n) ℝ} (hc : A ^ 3 = -A) :
    (A.rank : ℝ) = (-(A ^ 2)).trace := by
  let P := -(A ^ 2)
  have hp : P = A * (-A) := by simp [P, pow_two]
  have hpa : P * A = A := by
    change -(A ^ 2) * A = A
    rw [neg_mul, ← pow_succ, hc, neg_neg]
  have hr : P.rank = A.rank := le_antisymm
    (hp ▸ rank_mul_le_left _ _) (hpa ▸ rank_mul_le_left P A)
  have hid : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul]
    congr 1
    calc P * P = P * (A * -A) := congrArg (P * ·) hp
         _ = (P * A) * -A := (mul_assoc ..).symm
         _ = P := by rw [hpa, ← hp]
  rw [← hr]
  have ht := hid.isProj_range.trace
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht.symm

/-- Constancy of the dimension used in the frame definition on its specified component. -/
theorem adjoint_rank_on_domain (L : LieLattice n) (J₀ J : Fin n → ℝ)
    (hJ : J ∈ hermitianDomain L J₀) :
    (adjointMatrix L ℝ J).rank = (adjointMatrix L ℝ J₀).rank := by
  let f (x : Fin n → ℝ) := (-(adjointMatrix L ℝ x ^ 2)).trace
  have hc : Continuous f := by
    dsimp [f, adjointMatrix]
    fun_prop
  have h0 : J₀ ∈ periodPoints L := connectedComponentIn_nonempty_iff.mp ⟨J, hJ⟩
  have hP : ∀ x ∈ hermitianDomain L J₀, x ∈ periodPoints L := fun _ hx =>
    connectedComponentIn_subset _ _ hx
  let T := (Finset.range (n+1)).image (Nat.cast : ℕ → ℝ)
  have hm : Set.MapsTo f (hermitianDomain L J₀) (T : Set ℝ) := by
    intro x hx
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (rank_le_width (adjointMatrix L ℝ x))), rank_trace_period (hP x hx).1⟩
  have he := isPreconnected_connectedComponentIn.constant_of_mapsTo
    T.finite_toSet.isDiscrete hc.continuousOn hm hJ (mem_connectedComponentIn h0)
  exact_mod_cast (rank_trace_period (hP J hJ).1).trans
    (he.trans (rank_trace_period h0.1).symm)
end APZ
