/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.FinCases
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

attribute [-instance] CommCStarAlgebra.toNormedCommRing instCommCStarAlgebraComplex NonUnitalCStarAlgebra.toNormedSpace

namespace APZ
namespace PureShimura

open Matrix Complex

structure LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLattice n)

def adjointMatrix (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

/-- The Cartan involution matrix attached to the coordinate adjoint. -/
def cartanMatrix (J : Fin n → ℝ) := 1 + (2 : ℝ) • (adjointMatrix L ℝ J) ^ 2

def periodPoints : Set (Fin n → ℝ) :=
  {J | adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J ∧ (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def hermitianDomain : Set (Fin n → ℝ) := connectedComponentIn (periodPoints L) J₀

def complexDimension : ℕ := (adjointMatrix L ℝ J₀).rank / 2

abbrev FrameMatrix := Fin n → Fin (complexDimension L J₀) → ℂ

def IsFrame (J : Fin n → ℝ) (B : FrameMatrix L J₀) : Prop :=
  J ∈ hermitianDomain L J₀ ∧ (adjointMatrix L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = complexDimension L J₀

def arithmeticAction (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * adjointMatrix L ℤ x = adjointMatrix L ℤ (γ.1 *ᵥ x) * γ.1) ∧ arithmeticAction γ '' hermitianDomain L J₀ = hermitianDomain L J₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (f : FrameMatrix L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsFrame L J₀ J B}
  wt : ∀ J B, IsFrame L J₀ J B → ∀ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsFrame L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsFrame L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def Subvariety (W : Set (Fin n → ℝ)) : Prop :=
  Closed L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed L J₀ Γ A → Closed L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) - (krullDimension L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

def Atypical (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, Special L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension L J₀ Γ V + krullDimension L J₀ Γ T < krullDimension L J₀ Γ W + krullDimension L J₀ Γ S

def AtypFinite : Prop :=
  ∀ S V, Special L J₀ Γ S → Subvariety L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical L J₀ Γ S V Q) ∧ ∀ W, Atypical L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def WellDefined : Prop :=
  (∀ J ∈ hermitianDomain L J₀, Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}) ∧
  (∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S) ∧
  IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S

end PureShimura
namespace PureShimuraBounds

open PureShimura MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def congruenceSubgroup (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def CutOutOverField (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (adjointMatrix L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}
end PureShimuraBounds
end APZ

namespace APZ.PureShimura
open Matrix
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

/-- Coordinate space with the bracket specified by this lattice. -/
def Carrier (_L : LieLattice n) (R : Type) := Fin n → R

instance : AddCommGroup (Carrier L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance : Module K (Carrier L K) := inferInstanceAs (Module K (Fin n → K))
instance : FiniteDimensional K (Carrier L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

omit [CharZero K] in
theorem coordinate_add_lie (x y z : Fin n → K) :
    adjointMatrix L K (x + y) *ᵥ z =
      adjointMatrix L K x *ᵥ z + adjointMatrix L K y *ᵥ z := by
  sorry

omit [CharZero K] in
theorem coordinate_lie_add (x y z : Fin n → K) :
    adjointMatrix L K x *ᵥ (y + z) =
      adjointMatrix L K x *ᵥ y + adjointMatrix L K x *ᵥ z := by
  sorry

theorem coordinate_lie_self (x : Fin n → K) :
    adjointMatrix L K x *ᵥ x = 0 := by
  sorry

omit [CharZero K] in
theorem coordinate_leibniz (x y z : Fin n → K) :
    adjointMatrix L K x *ᵥ (adjointMatrix L K y *ᵥ z) =
      adjointMatrix L K (adjointMatrix L K x *ᵥ y) *ᵥ z +
      adjointMatrix L K y *ᵥ (adjointMatrix L K x *ᵥ z) := by
  sorry

instance : LieRing (Carrier L K) where
  bracket x y := adjointMatrix L K x *ᵥ y
  add_lie := coordinate_add_lie L K
  lie_add := coordinate_lie_add L K
  lie_self := coordinate_lie_self L K
  leibniz_lie := coordinate_leibniz L K

instance : LieAlgebra K (Carrier L K) where
  lie_smul _ _ _ := Matrix.mulVec_smul _ _ _

end APZ.PureShimura

namespace APZ
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}
def saturate (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ γ ∈ Γ, ∃ y ∈ W, x = arithmeticAction γ y}
theorem special_lift_iff (L : LieLattice n) (J₀ : Fin n → ℝ)
    {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ) (S : Set (Fin n → ℝ)) :
    Special L J₀ Γ S ↔ ∃ S', Special L J₀ Γ' S' ∧ saturate Γ S' = S := by
  sorry
theorem complexity_lift_iff (L : LieLattice n) (J₀ : Fin n → ℝ)
    {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ) (S : Set (Fin n → ℝ)) (ω : ℝ) :
    ComplexityAtMost L J₀ Γ ω S ↔
      ∃ S', ComplexityAtMost L J₀ Γ' ω S' ∧ saturate Γ S' = S := by
  sorry
end APZ

namespace APZ
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}

theorem special_complexity_minimum (L : LieLattice n) (J₀ : Fin n → ℝ)
    {Γ' Γ : Subgroup (GL (Fin n) ℤ)} (hle : Γ' ≤ Γ) (S : Set (Fin n → ℝ))
    (hs : Special L J₀ Γ S) :
    ∃ k : ℕ, IsLeast {m : ℕ | ComplexityAtMost L J₀ Γ m S} k ∧
      IsLeast {m : ℕ | ∃ S', Special L J₀ Γ' S' ∧ saturate Γ S' = S ∧
        ComplexityAtMost L J₀ Γ' m S'} k := by
  sorry
end APZ

namespace APZ
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}

theorem adjoint_rank_on_domain (L : LieLattice n) (J₀ J : Fin n → ℝ)
    (hJ : J ∈ hermitianDomain L J₀) :
    (adjointMatrix L ℝ J).rank = (adjointMatrix L ℝ J₀).rank := by
  sorry
end APZ

namespace APZ
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}

theorem cm_discriminant_transfer (a b c : ℤ) (τ μ : ℂ) (ω : ℝ)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hτ : 0 < τ.im)
    (he₁ : (a : ℂ) * τ + b = μ * τ) (he₂ : (c : ℂ) * τ - a = μ)
    (hb : |(b : ℝ)| ≤ ω) (hc : |(c : ℝ)| ≤ ω) :
    c ≠ 0 ∧ (c : ℂ) * τ ^ 2 - 2 * a * τ - b = 0 ∧
    4 * (a ^ 2 + b * c) < 0 ∧ |(4 * ((a : ℝ) ^ 2 + b * c))| ≤ 4 * ω ^ 2 ∧
    ∀ m n : ℤ, ∃ u v : ℤ,
      (c : ℂ) * τ * ((m : ℂ) * τ + n) = (u : ℂ) * τ + v := by
  sorry
end APZ

namespace APZ.PureShimura
open Matrix
variable {n : ℕ} (L : LieLattice n)
def cartanK (J : Fin n → ℝ) := LinearMap.ker (adjointMatrix L ℝ J).mulVecLin

def cartanP (J : Fin n → ℝ) := LinearMap.ker ((adjointMatrix L ℝ J) ^ 2 + 1).mulVecLin
variable {L : LieLattice n} {J : Fin n → ℝ}

theorem cartan_structure (h : J ∈ periodPoints L) :
    (killingMatrix L ℚ).det ≠ 0 ∧ LieAlgebra.IsSemisimple ℚ (Carrier L ℚ) ∧
    LieAlgebra.IsSemisimple ℝ (Carrier L ℝ) ∧
    cartanMatrix L J * cartanMatrix L J = 1 ∧
    (∀ x y, cartanMatrix L J *ᵥ (adjointMatrix L ℝ x *ᵥ y) =
      adjointMatrix L ℝ (cartanMatrix L J *ᵥ x) *ᵥ (cartanMatrix L J *ᵥ y)) ∧
    IsCompl (cartanK L J) (cartanP L J) ∧
    (∀ x ∈ cartanK L J, x ≠ 0 → x ⬝ᵥ (killingMatrix L ℝ *ᵥ x) < 0) ∧
    (∀ x ∈ cartanP L J, x ≠ 0 → 0 < x ⬝ᵥ (killingMatrix L ℝ *ᵥ x)) := by
  sorry
end APZ.PureShimura

namespace APZ.PureShimura
open Matrix
variable {n : ℕ} {L : LieLattice n} {J : Fin n → ℝ}
def realCoords (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

def realSpan (W : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (realCoords '' (W : Set (Fin n → ℚ)))
variable (U : LieSubalgebra ℚ (Carrier L ℚ))
def idealCoords (I : LieIdeal ℚ U) : Submodule ℚ (Fin n → ℚ) :=
  I.toSubmodule.map U.toSubmodule.subtype
theorem realSpan_bracket_closed {x y : Fin n → ℝ}
    (hx : x ∈ realSpan U.toSubmodule) (hy : y ∈ realSpan U.toSubmodule) :
    adjointMatrix L ℝ x *ᵥ y ∈ realSpan U.toSubmodule := by
  sorry

def realSpanLie : LieSubalgebra ℝ (Carrier L ℝ) where
  toSubmodule := realSpan U.toSubmodule
  lie_mem' := realSpan_bracket_closed U
theorem cartan_reductivity {J₀ : Fin n → ℝ} (h : J ∈ domain L J₀ U.toSubmodule) :
    LieAlgebra.radical ℚ U = LieAlgebra.center ℚ U ∧
    LieAlgebra.HasTrivialRadical ℚ (LieAlgebra.derivedSeries ℚ U 1) ∧
    LieAlgebra.IsSemisimple ℚ (LieAlgebra.derivedSeries ℚ U 1) ∧
    IsCompl (LieAlgebra.derivedSeries ℚ U 1) (LieAlgebra.center ℚ U) ∧
    (∀ z ∈ LieAlgebra.center ℝ (realSpanLie U), z.val ∈ cartanK L J) ∧
    realSpan (idealCoords U (LieAlgebra.center ℚ U)) ≤ cartanK L J ∧
    realSpan U.toSubmodule ⊓ cartanP L J =
      realSpan (idealCoords U (LieAlgebra.derivedSeries ℚ U 1)) ⊓ cartanP L J := by
  sorry
end APZ.PureShimura

namespace APZ.PureShimura
open Matrix Complex
open scoped ComplexOrder
variable {n : ℕ} {L : LieLattice n} {J₀ J : Fin n → ℝ} {B : FrameMatrix L J₀}
variable {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : FrameMatrix L J₀ → ℂ}
variable (L J₀) in
def peterssonValue (k : ℕ) (f : FrameMatrix L J₀ → ℂ) (B : FrameMatrix L J₀) : ℝ :=
  ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k
theorem exists_frame_of_mem_hermitianDomain (hJ : J ∈ hermitianDomain L J₀) :
    ∃ B : FrameMatrix L J₀, IsFrame L J₀ J B := by
  sorry
theorem IsForm.petersson_descends (hf : IsForm L J₀ Γ k f) :
    ∃ N : hermitianDomain L J₀ → ℝ, ∀ (x : hermitianDomain L J₀) (B : FrameMatrix L J₀),
      IsFrame L J₀ x B → ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).PosDef ∧
        peterssonValue L J₀ k f B = N x := by
  sorry
theorem IsForm.existsUnique_bounded_petersson (hf : IsForm L J₀ Γ k f) :
    ∃! N : hermitianDomain L J₀ → ℝ,
      (∀ (x : hermitianDomain L J₀) (B : FrameMatrix L J₀), IsFrame L J₀ x B →
        ‖f B‖ ^ 2 * ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det.re ^ k = N x) ∧
      ∃ C : ℝ, ∀ x, 0 ≤ N x ∧ N x ≤ C := by
  sorry
end APZ.PureShimura

namespace APZ.PureShimura
open Matrix
variable {n : ℕ} {L : LieLattice n} {J₀ J : Fin n → ℝ} {Γ Γ' : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : FrameMatrix L J₀ → ℂ} {B : FrameMatrix L J₀}

theorem closed_iff_invariant_and_subgroupClosed (hle : Γ' ≤ Γ)
    (ha : ∀ g ∈ Γ, IsAut L J₀ g) [Γ'.IsFiniteRelIndex Γ] (W : Set (Fin n → ℝ)) :
    Closed L J₀ Γ W ↔
      (∀ g ∈ Γ, Set.MapsTo (arithmeticAction g) W W) ∧ Closed L J₀ Γ' W := by
  sorry
theorem IsForm.exists_descended_separator [Γ'.IsFiniteRelIndex Γ] (hf : IsForm L J₀ Γ' k f)
    (ha : ∀ g ∈ Γ, IsAut L J₀ g) {W : Set (Fin n → ℝ)}
    (hstable : ∀ g ∈ Γ, Set.MapsTo (arithmeticAction g) W W)
    (hz : ∀ x ∈ W, ∀ C, IsFrame L J₀ x C → f C = 0)
    (hB : IsFrame L J₀ J B) (hne : f B ≠ 0) :
    ∃ r, 0 < r ∧ r ≤ Γ'.relIndex Γ ∧ ∃ u, IsForm L J₀ Γ (k*r) u ∧ u B ≠ 0 ∧
      ∀ x ∈ W, ∀ C, IsFrame L J₀ x C → u C = 0 := by
  sorry
end APZ.PureShimura

namespace APZ.ProductIndex
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)

theorem index_level_three {Γ : Subgroup (GL (Fin n) ℤ)} {s : ℕ}
    (hs : Small L s) (h : Index L J Γ s) :
    Index L J (Γ ⊓ congruenceSubgroup L J 3) (max s (s * 3 ^ (s^2))) := by
  sorry
end APZ.ProductIndex

namespace APZ.ProductIndex
open PureShimura PureShimuraBounds Matrix
open scoped Pointwise
variable {m N : ℕ} {d : Fin m → ℕ}
abbrev BlockCoord {k : ℕ} (r : Fin k → ℕ) := Σ a : Fin k, Fin (r a)
variable (e : BlockCoord d ≃ Fin N) (F : ∀ a, LieLattice (d a))

def blocks (R : Type*) [CommRing R] :
    (∀ a, Matrix (Fin (d a)) (Fin (d a)) R) →+* Matrix (Fin N) (Fin N) R :=
  (reindexRingEquiv R e).toRingHom.comp (blockDiagonal'RingHom (fun a => Fin (d a)) R)

def coeffBlocks (u : BlockCoord d) : ∀ a, Matrix (Fin (d a)) (Fin (d a)) ℤ :=
  Pi.single u.1 ((F u.1).c u.2)

def directC (u : Fin N) := blocks e ℤ (coeffBlocks F (e.symm u))
theorem directSum_alt (i j k : Fin N) :
    directC e F i k j = -directC e F j k i := by
  sorry

theorem directSum_jac (i j : Fin N) :
    directC e F i * directC e F j - directC e F j * directC e F i =
      ∑ k, directC e F i k j • directC e F k := by
  sorry
def directSum : LieLattice N where
  c := directC e F
  alt := directSum_alt e F
  jac := directSum_jac e F
def part {R : Type*} (x : Fin N → R) (a : Fin m) : Fin (d a) → R :=
  fun i => x (e ⟨a,i⟩)

def blockGL : (∀ a, GL (Fin (d a)) ℤ) →* GL (Fin N) ℤ :=
  (Units.map (blocks e ℤ).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

def productGroup (Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)) : Subgroup (GL (Fin N) ℤ) :=
  (Subgroup.pi Set.univ Γ).map (blockGL e)
variable (J₀ : Fin N → ℝ)
theorem complexDimension_directSum (hJ : J₀ ∈ periodPoints (directSum e F)) :
    complexDimension (directSum e F) J₀ = ∑ a, complexDimension (F a) (part e J₀ a) := by
  sorry
theorem hermitianDomain_directSum_iff (hJ : J₀ ∈ periodPoints (directSum e F)) (x : Fin N → ℝ) :
    x ∈ hermitianDomain (directSum e F) J₀ ↔
    ∀ a, part e x a ∈ hermitianDomain (F a) (part e J₀ a) := by
  sorry
theorem product_level_three (hJ : J₀ ∈ periodPoints (directSum e F))
    (Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)) :
    let Γ' := fun a => Γ a ⊓ congruenceSubgroup (F a) (part e J₀ a) 3
    productGroup e Γ' ⊓ congruenceSubgroup (directSum e F) J₀ 3 = productGroup e Γ' := by
  sorry
theorem index_directSum (hJ : J₀ ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J₀ a) (Γ a) (s a)) :
    Index (directSum e F) J₀ (productGroup e Γ) (2 ^ (N^2) * ∏ a, s a) := by
  sorry
theorem congruence_off_diagonal_zero (hJ : J₀ ∈ periodPoints (directSum e F))
    {M : ℕ} (hM : 2 ≤ M) {g : GL (Fin N) ℤ}
    (hg : g ∈ congruenceSubgroup (directSum e F) J₀ M)
    {a b : Fin m} (hab : a ≠ b) (i : Fin (d a)) (j : Fin (d b)) :
    g.val (e ⟨a,i⟩) (e ⟨b,j⟩) = 0 := by
  sorry
end APZ.ProductIndex

namespace APZ.MumfordTate
open PureShimura Matrix Set
variable {n : ℕ}
def coefficients (J : Fin n → ℝ) (f : ℝ →ₗ[ℚ] ℚ) : Fin n → ℚ := f ∘ J

def mtLie (L : LieLattice n) (J : Fin n → ℝ) : LieSubalgebra ℚ (Carrier L ℚ) :=
  LieSubalgebra.lieSpan ℚ (Carrier L ℚ) (range (coefficients J))
theorem mtLie_le_iff {L : LieLattice n} {J : Fin n → ℝ} (U : LieSubalgebra ℚ (Carrier L ℚ)) :
    mtLie L J ≤ U ↔ J ∈ realSpan U.toSubmodule := by
  sorry
theorem saturation_isLeast {L : LieLattice n} {J₀ J : Fin n → ℝ}
    (Γ : Subgroup (GL (Fin n) ℤ)) (hΓ : ∀ g ∈ Γ, IsAut L J₀ g) (hJ : J ∈ hermitianDomain L J₀) :
    IsLeast {S | Special L J₀ Γ S ∧ J ∈ S}
      (saturate Γ (domain L J₀ (mtLie L J).toSubmodule)) := by
  sorry
end APZ.MumfordTate

namespace APZ
open Matrix Module
def integerSpan {n : ℕ} (A : Set (Fin n → ℤ)) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)

def rowKernel {R : ℕ} (A : Set (Fin R → ℤ)) : Submodule ℚ (Fin R → ℚ) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ) (integerSpan A)

def integralPoints {R : ℕ} (U : Submodule ℚ (Fin R → ℚ)) : Submodule ℤ (Fin R → ℤ) :=
  (U.restrictScalars ℤ).comap (LinearMap.pi fun i =>
    (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.proj i))

def actionRows {n R : ℕ} (A : Set (Fin n → ℤ)) (E : Fin n → Matrix (Fin R) (Fin R) ℤ) :
    Set (Fin R → ℤ) :=
  {v | ∃ a ∈ A, ∃ i, v = fun k => ∑ j, a j * E j i k}
theorem cramer_basis_transfer {n m r : ℕ} (A : Set (Fin n → ℤ)) (src : Fin m → Fin n)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (hr : finrank ℚ (integerSpan A) = r)
    (hg : Set.InjOn (fun x : Fin n → ℚ => x ∘ src) (integerSpan A)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Real.sqrt r * ω)^r ∧
      ∀ (H : ℝ) (w : Fin m → ℤ) (x : Fin n → ℚ), x ∈ integerSpan A →
        (∀ i, x (src i) = (w i : ℚ)) → (∀ i, |(w i : ℝ)| ≤ H) →
        ∃ z : Fin n → ℤ, (∀ i, (z i : ℚ) = q * x i) ∧
          ∀ i, |(z i : ℝ)| ≤ r * (Real.sqrt r * ω)^r * H := by
  sorry
theorem graph_basis_height {m n : ℕ} (U : Submodule ℚ (Fin m → ℚ)) (φ : U →ₗ[ℚ] (Fin n → ℚ))
    (A : Set (Fin (m+n) → ℤ)) {ω : ℝ} (hω : 0 ≤ ω)
    (ha : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (hgraph : (integerSpan A : Set (Fin (m+n) → ℚ)) =
      Set.range (fun u : U => Fin.append u.val (φ u))) :
    let r := finrank ℚ U
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Real.sqrt r * ω)^r ∧
      ∀ (H : ℝ) (w : Fin m → ℤ) (hw : (fun i => (w i : ℚ)) ∈ U),
        (∀ i, |(w i : ℝ)| ≤ H) → ∃ z : Fin n → ℤ,
          (∀ i, (z i : ℚ) = q * φ ⟨_, hw⟩ i) ∧ ∀ i, |(z i : ℝ)| ≤ r * (Real.sqrt r * ω)^r * H := by
  sorry
theorem bounded_kernel_generators {R t : ℕ} (A : Set (Fin R → ℤ)) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ B) (ht : finrank ℚ (integerSpan A) = t) :
    ∃ W : Matrix (Fin R) (Fin (R-t)) ℤ,
      (∀ i j, |(W i j : ℝ)| ≤ (Real.sqrt t * B)^t) ∧
      LinearIndependent ℚ (W.map (fun z => (z : ℚ))).col ∧
      Submodule.span ℚ (Set.range (W.map (fun z => (z : ℚ))).col) = rowKernel A := by
  sorry
theorem orthogonal_fixed_discriminant {n R t : ℕ} (A : Set (Fin n → ℤ))
    (E : Fin n → Matrix (Fin R) (Fin R) ℤ) (Q : Matrix (Fin R) (Fin R) ℤ)
    {ω β q₀ : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ (n : ℝ)*β*ω) (hβ : 0 ≤ β) (hq : 1 ≤ q₀)
    (hA : ∀ a ∈ A, ∀ j, |(a j : ℝ)| ≤ ω) (hE : ∀ j i k, |(E j i k : ℝ)| ≤ β)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ q₀) (ht : finrank ℚ (integerSpan (actionRows A E)) = t)
    (b : Basis (Fin (R-t)) ℤ (integralPoints (rowKernel (actionRows A E)))) :
    let U : Matrix (Fin R) (Fin (R-t)) ℤ := of fun i j => (b j).val i
    |((Uᵀ * Q * U).det : ℝ)| ≤ (R : ℝ)^(R^2 + 3*R) * q₀^R * ((n : ℝ)*β*ω)^(2*R^2) := by
  sorry
theorem complexityAtMost_orthogonal_transfer {n R : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) {ω β q₀ : ℝ} {S : Set (Fin n → ℝ)}
    (hS : PureShimuraBounds.ComplexityAtMost L J₀ Γ ω S)
    (E : Fin n → Matrix (Fin R) (Fin R) ℤ) (Q : Matrix (Fin R) (Fin R) ℤ)
    (hR : 1 ≤ R) (hB : 1 ≤ (n : ℝ)*β*ω) (hβ : 0 ≤ β) (hq : 1 ≤ q₀)
    (hE : ∀ j i k, |(E j i k : ℝ)| ≤ β) (hQ : ∀ i j, |(Q i j : ℝ)| ≤ q₀) :
    ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ j, |(a j : ℝ)| ≤ ω) ∧
      (∀ x ∈ integerSpan A, ∀ y ∈ integerSpan A,
        PureShimura.adjointMatrix L ℚ x *ᵥ y ∈ integerSpan A) ∧
      S = {J | ∃ γ ∈ Γ, ∃ J' ∈ PureShimura.domain L J₀ (integerSpan A),
        J = PureShimura.arithmeticAction γ J'} ∧
      let K := rowKernel (actionRows A E)
      let k := R - finrank ℚ (integerSpan (actionRows A E))
      finrank ℤ (integralPoints K) = k ∧ (∃ W : Matrix (Fin R) (Fin k) ℤ,
        (∀ i j, |(W i j : ℝ)| ≤ (Real.sqrt R * ((n : ℝ)*β*ω))^R) ∧
        LinearIndependent ℚ (W.map (fun z => (z : ℚ))).col ∧
        Submodule.span ℚ (Set.range (W.map (fun z => (z : ℚ))).col) = K) ∧
      ∀ b : Basis (Fin k) ℤ (integralPoints K),
        let U : Matrix (Fin R) (Fin k) ℤ := of fun i j => (b j).val i
        |((Uᵀ * Q * U).det : ℝ)| ≤ (R : ℝ)^(R^2 + 3*R) * q₀^R * ((n : ℝ)*β*ω)^(2*R^2) := by
  sorry
end APZ

namespace APZ.Isogeny
open Matrix
open scoped Matrix
abbrev Mat₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Mat₃ (R : Type*) := Matrix (Fin 3) (Fin 3) R
def sl₂ (x : Fin 3 → ℚ) : Mat₂ ℚ := !![x 0, x 1; x 2, -x 0]

def numerator (M : Mat₂ ℤ) : Mat₃ ℤ :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  !![a*d + b*c, -(a*c), b*d; -2*a*b, a^2, -b^2; 2*c*d, -c^2, d^2]

def phi (M : Mat₂ ℤ) : Mat₃ ℚ :=
  (M.det : ℚ)⁻¹ • (numerator M).map (Int.castRingHom ℚ)

def Primitive (M : Mat₂ ℤ) : Prop :=
  Finset.univ.gcd (fun ij : Fin 2 × Fin 2 => (M ij.1 ij.2).natAbs) = 1

def integralSpan (A : Set (Fin 6 → ℤ)) : Submodule ℚ (Fin 6 → ℚ) :=
  Submodule.span ℚ ((fun (a : Fin 6 → ℤ) i => (a i : ℚ)) '' A)
theorem exists_primitive_isogeny_of_graph_span (g : Mat₂ ℚ) (hg : 0 < g.det)
    {A : Set (Fin 6 → ℤ)} {ω : ℝ} (hA : ∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω)
    (hspan : ∀ v, v ∈ integralSpan A ↔
      sl₂ (fun i : Fin 3 => v (i.natAdd 3)) =
        g * sl₂ (fun i : Fin 3 => v (i.castAdd 3)) * g⁻¹) :
    ∃ (M : Mat₂ ℤ) (t : ℚ), Primitive M ∧ 0 < M.det ∧ t ≠ 0 ∧
      g = t • M.map (Int.castRingHom ℚ) ∧
      (∀ x, sl₂ (phi M *ᵥ x) = g * sl₂ x * g⁻¹) ∧
      (M.det : ℝ) ≤ 3 * Real.sqrt 3 * ω ^ 3 ∧ 3 * Real.sqrt 3 * ω ^ 3 < 6 * ω ^ 3 := by
  sorry
end APZ.Isogeny

namespace APZ.Degrees
open IntermediateField PureShimuraBounds Set
open scoped Cardinal IntermediateField

theorem finite_extension {K : IntermediateField ℚ ℂ} {D : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (L : IntermediateField K ℂ) [FiniteDimensional K L] :
    FinitelyGeneratedOfDegree (Module.finrank K L * D) (L.restrictScalars ℚ) := by
  sorry
theorem adjoin_root {K : IntermediateField ℚ ℂ} {D R : ℕ} (hK : FinitelyGeneratedOfDegree D K)
    {ξ : ℂ} {p : Polynomial ℚ} (hp : p ≠ 0) (hξ : Polynomial.aeval ξ p = 0)
    (hd : p.natDegree ≤ R) :
    FinitelyGeneratedOfDegree (R * D) ((adjoin K {ξ}).restrictScalars ℚ) := by
  sorry
theorem compositum_number_field {K N : IntermediateField ℚ ℂ} {D D₀ : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) [FiniteDimensional ℚ N]
    (hN : Module.finrank ℚ N ≤ D₀) : FinitelyGeneratedOfDegree (D₀ * D) (N ⊔ K) := by
  sorry
theorem compositum_of_trdeg_add {K L : IntermediateField ℚ ℂ} {D₁ D₂ : ℕ}
    (hK : FinitelyGeneratedOfDegree D₁ K) (hL : FinitelyGeneratedOfDegree D₂ L)
    (hdisj : Algebra.trdeg ℚ ↥(K ⊔ L) = Algebra.trdeg ℚ K + Algebra.trdeg ℚ L) :
    FinitelyGeneratedOfDegree (D₁ * D₂) (K ⊔ L) := by
  sorry
theorem coordinate_field_relative_degree {K : IntermediateField ℚ ℂ} {D r : ℕ}
    (hK : FinitelyGeneratedOfDegree D K) (c : Fin r → ℂ)
    {ι : Type} {t₀ : ι → adjoin K (range c)} (ht₀ : IsTranscendenceBasis K t₀) :
    FinitelyGeneratedOfDegree
      (D * Module.finrank (adjoin K (range t₀)) (adjoin K (range c)))
      ((adjoin K (range c)).restrictScalars ℚ) := by
  sorry
end APZ.Degrees

namespace APZ.Segre
open MvPolynomial
variable {m r : ℕ} {K : Type} [Field K] [Algebra K ℂ]
def rayZeros {ι : Type} (F : Set (MvPolynomial ι K)) (x : ι → ℂ) : Prop :=
  ∀ P ∈ F, ∀ s : ℂ, s ≠ 0 → aeval (s • x) P = 0

def coordinates (x : Fin m → ℂ) (y : Fin r → ℂ) (ij : Fin m × Fin r) : ℂ :=
  x ij.1 * y ij.2

def fiberEquation (c : Fin r → K) (j₀ : Fin r) (ij : Fin m × Fin r) :
    MvPolynomial (Fin m × Fin r) K := X ij - C (c ij.2) * X (ij.1, j₀)

def fiberFamily (F : Set (MvPolynomial (Fin m) K)) (c : Fin r → K) (j₀ : Fin r) :=
  (rename (fun i => (i,j₀))) '' F ∪ Set.range (fiberEquation (m := m) c j₀)
theorem fiber_equations (F : Set (MvPolynomial (Fin m) K)) (δ : ℕ)
    (hF : ∀ P ∈ F, P.totalDegree ≤ δ) (c : Fin r → K) (j₀ : Fin r) (hc : c j₀ = 1) :
    (∀ Q ∈ fiberFamily F c j₀, Q.totalDegree ≤ max δ 1) ∧
    ∀ (x : Fin m → ℂ) (y : Fin r → ℂ), x ≠ 0 → y ≠ 0 →
      (rayZeros (fiberFamily F c j₀) (coordinates x y) ↔
       rayZeros F x ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ j, y j = t * algebraMap K ℂ (c j)) := by
  sorry
end APZ.Segre

namespace APZ.ProductIndex
open PureShimura PureShimuraBounds Matrix
variable {m N : ℕ} {d : Fin m → ℕ} (e : BlockCoord d ≃ Fin N)
def assemble {R : Type*} (x : ∀ a, Fin (d a) → R) (i : Fin N) : R :=
  x (e.symm i).1 (e.symm i).2
variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)
def squareCoords (n : ℕ) : BlockCoord (fun _ : Fin 2 => n) ≃ Fin (2*n) :=
  finSigmaFinEquiv.trans (finCongr (by simp))

abbrev squareLattice := directSum (squareCoords n) (fun _ => L)
abbrev squarePoint := assemble (squareCoords n) (fun _ => J)
abbrev squareGroup (Γ : Subgroup (GL (Fin n) ℤ)) := productGroup (squareCoords n) (fun _ => Γ)


theorem square_small {s : ℕ} (hs : Small L s) : Small (squareLattice L) (2*s) := by
  sorry
theorem square_level_three (hJ : J ∈ periodPoints L) (Γ : Subgroup (GL (Fin n) ℤ)) :
    let Γ' := Γ ⊓ congruenceSubgroup L J 3
    squareGroup Γ' ⊓ congruenceSubgroup (squareLattice L) (squarePoint J) 3 = squareGroup Γ' := by
  sorry
end APZ.ProductIndex

namespace APZ.SimpleAtoms
open PureShimura PureShimuraBounds ProductIndex Matrix
variable {m N : ℕ} {d : Fin m → ℕ} (e : BlockCoord d ≃ Fin N) (F : ∀ a, LieLattice (d a)) (J : Fin N → ℝ)

theorem productIndex_factorial (hJ : J ∈ periodPoints (directSum e F))
    {Γ : ∀ a, Subgroup (GL (Fin (d a)) ℤ)} {s : Fin m → ℕ}
    (hΓ : ∀ a, Index (F a) (part e J a) (Γ a) (s a)) :
    Index (directSum e F) J (productGroup e Γ) ((N / 3).factorial * ∏ a, s a) := by
  sorry
end APZ.SimpleAtoms

namespace APZ.SimpleAtoms
open PureShimura PureShimuraBounds ProductIndex Matrix
variable {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ)

theorem square_level_three_index (hJ : J ∈ periodPoints L) {Γ : Subgroup (GL (Fin n) ℤ)}
    {s : ℕ} (hs : Small L s) (hΓ : Index L J Γ s) :
    let s' := max s (s * 3 ^ (s^2))
    Index (squareLattice L) (squarePoint J) (squareGroup (Γ ⊓ congruenceSubgroup L J 3))
      (max (2*s) (2^s * s'^2)) := by
  sorry
end APZ.SimpleAtoms

namespace APZ
open PureShimura MvPolynomial
variable {n r : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

theorem homogeneous_evaluation_form (θ : Fin r → FrameMatrix L J₀ → ℂ)
    (hθ : ∀ i, IsForm L J₀ Γ k (θ i)) (p : MvPolynomial (Fin r) ℂ) {m : ℕ}
    (hp : p.IsHomogeneous m) :
    IsForm L J₀ Γ (k*m) (fun B => eval (θ · B) p) := by
  sorry
theorem ray_vanishing_components (x : Fin r → ℂ) (p : MvPolynomial (Fin r) ℂ) :
    (∀ s : ℂ, s ≠ 0 → eval (s • x) p = 0) ↔
    ∀ m ≤ p.totalDegree, eval x (homogeneousComponent m p) = 0 := by
  sorry
end APZ

namespace APZ.Hecke
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}
def rationalize : GL (Fin n) ℤ →* GL (Fin n) ℚ :=
  Units.map (Int.castRingHom ℚ).mapMatrix.toMonoidHom

def realAction (g : GL (Fin n) ℚ) (x : Fin n → ℝ) :=
  (Rat.castHom ℝ).mapMatrix g.val *ᵥ x

def heckeIndex (Γ : Subgroup (GL (Fin n) ℤ)) (φ : GL (Fin n) ℚ) : ℕ :=
  let H := Γ.map rationalize
  (H ⊓ H.comap (MulAut.conj φ).toMonoidHom).relIndex H

def SpansGraph (A : Set (Fin (n+n) → ℤ)) (φ : GL (Fin n) ℚ) : Prop :=
  (integerSpan A : Set (Fin (n+n) → ℚ)) =
    Set.range (fun x => Fin.append x (φ.val *ᵥ x))
end APZ.Hecke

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
  sorry
end APZ.Hecke

namespace APZ
open PureShimura PureShimuraBounds Matrix
variable {n : ℕ}
theorem sl2_period_exists :
    ∃ (L : LieLattice 3) (J₀ : Fin 3 → ℝ), Small L 3 ∧
      J₀ ∈ periodPoints L ∧ complexDimension L J₀ = 1 := by
  sorry
end APZ
