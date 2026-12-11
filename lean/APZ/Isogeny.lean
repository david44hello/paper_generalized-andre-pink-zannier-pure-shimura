/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Modular isogeny degree transfer, Proposition 2.6(3) of Paper A v1.06. -/

@[expose] public section
noncomputable section
namespace APZ.Isogeny

open Matrix
open scoped Matrix

abbrev Mat₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Mat₃ (R : Type*) := Matrix (Fin 3) (Fin 3) R

/-- Coordinates in the paper's diagonal, upper, lower basis of trace-zero matrices. -/
def sl₂ (x : Fin 3 → ℚ) : Mat₂ ℚ := !![x 0, x 1; x 2, -x 0]

/-- The coordinate parametrization covers exactly the rational trace-zero matrices. -/
theorem range_sl₂ : Set.range sl₂ = {X : Mat₂ ℚ | X.trace = 0} := by
  ext X
  constructor
  · rintro ⟨x, rfl⟩
    simp [sl₂, Matrix.trace, Fin.sum_univ_two]
  · intro h
    have hd : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using h
    refine ⟨![X 0 0, X 0 1, X 1 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl₂]
    linarith

def numerator (M : Mat₂ ℤ) : Mat₃ ℤ :=
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  !![a*d + b*c, -(a*c), b*d; -2*a*b, a^2, -b^2; 2*c*d, -c^2, d^2]

def phi (M : Mat₂ ℤ) : Mat₃ ℚ :=
  (M.det : ℚ)⁻¹ • (numerator M).map (Int.castRingHom ℚ)

/-- The explicit matrix acts by conjugation in the specified coordinates. -/
theorem phi_conjugation (M : Mat₂ ℤ) (x : Fin 3 → ℚ) :
    sl₂ (phi M *ᵥ x) =
      M.map (Int.castRingHom ℚ) * sl₂ x * (M.map (Int.castRingHom ℚ))⁻¹ := by
  have hdet : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := (Int.cast_det M).symm
  rw [Matrix.inv_def, Ring.inverse_eq_inv, hdet, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl₂, phi, numerator, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.smul_apply] <;> ring

/-- The gcd of the absolute values of all four entries is one. -/
def Primitive (M : Mat₂ ℤ) : Prop :=
  Finset.univ.gcd (fun ij : Fin 2 × Fin 2 => (M ij.1 ij.2).natAbs) = 1

private theorem squares_gcd {M : Mat₂ ℤ} (hp : Primitive M) :
    Finset.univ.gcd (fun ij : Fin 2 × Fin 2 => (M ij.1 ij.2).natAbs ^ 2) = 1 := by
  by_contra hn
  obtain ⟨p, hp', hd⟩ := Nat.exists_prime_and_dvd hn
  have h : p ∣ Finset.univ.gcd (fun ij : Fin 2 × Fin 2 => (M ij.1 ij.2).natAbs) := by
    apply Finset.dvd_gcd
    intro ij hij
    exact hp'.dvd_of_dvd_pow (hd.trans (Finset.gcd_dvd hij))
  rw [show Finset.univ.gcd _ = 1 from hp] at h
  exact hp'.not_dvd_one h

/-- Every common integer denominator of the adjoint matrix is divisible by det M. -/
theorem det_dvd_denominator {M : Mat₂ ℤ} (hp : Primitive M) (hM : M.det ≠ 0)
    {q : ℤ} {C : Mat₃ ℤ} (hC : (q : ℚ) • phi M = C.map (Int.castRingHom ℚ)) :
    M.det ∣ q := by
  have hd (i j : Fin 3) : M.det ∣ q * numerator M i j := by
    refine ⟨C i j, ?_⟩
    have he := congrArg (fun T : Mat₃ ℚ => T i j) hC
    have hN : (M.det : ℚ) ≠ 0 := by exact_mod_cast hM
    change (q : ℚ) * ((M.det : ℚ)⁻¹ * (numerator M i j : ℚ)) = (C i j : ℚ) at he
    field_simp at he
    exact_mod_cast (by linarith only [he] : (q : ℚ) * (numerator M i j : ℚ) =
      (M.det : ℚ) * (C i j : ℚ))
  have hs (i j : Fin 2) : M.det ∣ q * M i j ^ 2 := by
    fin_cases i <;> fin_cases j
    · simpa [numerator] using hd 1 1
    · simpa [numerator] using hd 1 2
    · simpa [numerator] using hd 2 1
    · simpa [numerator] using hd 2 2
  have hg : M.det.natAbs ∣ Finset.univ.gcd
      (fun ij : Fin 2 × Fin 2 => q.natAbs * (M ij.1 ij.2).natAbs ^ 2) := by
    apply Finset.dvd_gcd
    intro ij _
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (hs ij.1 ij.2)
  rw [Finset.gcd_mul_left, squares_gcd hp, mul_one] at hg
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hg)

/-- The integer denominators of the adjoint matrix are exactly the multiples of det M. -/
theorem denominator_iff_det_dvd {M : Mat₂ ℤ} (hp : Primitive M) (hM : M.det ≠ 0) (q : ℤ) :
    (∃ C : Mat₃ ℤ, (q : ℚ) • phi M = C.map (Int.castRingHom ℚ)) ↔ M.det ∣ q := by
  constructor
  · rintro ⟨C, hC⟩
    exact det_dvd_denominator hp hM hC
  · rintro ⟨k, rfl⟩
    refine ⟨k • numerator M, ?_⟩
    ext i j
    change ((M.det * k : ℤ) : ℚ) * ((M.det : ℚ)⁻¹ * (numerator M i j : ℚ)) =
      ((k * numerator M i j : ℤ) : ℚ)
    have hN : (M.det : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Int.cast_mul]
    field_simp [hN]

/-- Three-dimensional row Hadamard bound in the paper's entrywise norm. -/
theorem abs_det_three_le {B : Mat₃ ℝ} {ω : ℝ} (hb : ∀ i j, |B i j| ≤ ω) :
    |B.det| ≤ 3 * Real.sqrt 3 * ω ^ 3 := by
  have hω := (abs_nonneg (B 0 0)).trans (hb 0 0)
  have hrow (i : Fin 3) : B i ⬝ᵥ B i ≤ 3 * ω ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin 3, ω ^ 2 := Finset.sum_le_sum fun j _ => by
        simpa [sq_abs, pow_two] using pow_le_pow_left₀ (abs_nonneg _) (hb i j) 2
      _ = _ := by simp
  have hpos (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
  let v := B 1 ⨯₃ B 2
  have hv : v ⬝ᵥ v ≤ (3 * ω ^ 2) * (3 * ω ^ 2) := by
    dsimp [v]
    rw [cross_dot_cross, dotProduct_comm (B 2) (B 1)]
    exact (sub_le_self _ (mul_self_nonneg _)).trans
      (mul_le_mul (hrow 1) (hrow 2) (hpos _) (by positivity))
  have hdet : B.det = B 0 ⬝ᵥ v := by
    rw [triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  have hsq : B.det ^ 2 ≤ (3 * ω ^ 2) * ((3 * ω ^ 2) * (3 * ω ^ 2)) := by
    rw [hdet]
    refine le_trans ?_ (mul_le_mul (hrow 0) hv (hpos v) (by positivity))
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B 0) v
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  calc
    _ ≤ _ := hsq
    _ = _ := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def firstHalf : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi fun i => LinearMap.proj (i.castAdd 3)

def secondHalf : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi fun i => LinearMap.proj (i.natAdd 3)

/-- A rational graph in the six coordinates of the direct-sum lattice. -/
def graph (F : Mat₃ ℚ) : Submodule ℚ (Fin 6 → ℚ) :=
  LinearMap.ker (secondHalf - F.mulVecLin.comp firstHalf)

theorem mem_graph_iff (F : Mat₃ ℚ) (v : Fin 6 → ℚ) :
    v ∈ graph F ↔ (fun i : Fin 3 => v (i.natAdd 3)) =
      F *ᵥ (fun i : Fin 3 => v (i.castAdd 3)) :=
  sub_eq_zero

/-- The integer span witness appearing inside the vendored complexity definition. -/
def integralSpan (A : Set (Fin 6 → ℤ)) : Submodule ℚ (Fin 6 → ℚ) :=
  Submodule.span ℚ ((fun (a : Fin 6 → ℤ) i => (a i : ℚ)) '' A)

/-- Extract three graph generators with independent first halves. Their determinant
clears all denominators, without an index or saturation assumption on the generators. -/
theorem denominator_of_graph_span {F : Mat₃ ℚ} {A : Set (Fin 6 → ℤ)} {ω : ℝ}
    (hspan : integralSpan A = graph F) (hA : ∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) :
    ∃ (q : ℤ) (C : Mat₃ ℤ), q ≠ 0 ∧
      (q : ℚ) • F = C.map (Int.castRingHom ℚ) ∧ |(q : ℝ)| ≤ 3 * Real.sqrt 3 * ω^3 := by
  classical
  let liftQ := fun (a : Fin 6 → ℤ) i => (a i : ℚ)
  let T := firstHalf '' (liftQ '' A)
  have ht : ⊤ ≤ Submodule.span ℚ T := by
    intro x _
    have hx : Fin.append x (F *ᵥ x) ∈ graph F := (mem_graph_iff _ _).2 (by
      simp only [Fin.append_left, Fin.append_right])
    change x ∈ Submodule.span ℚ (firstHalf '' (liftQ '' A))
    rw [← Submodule.map_span]
    refine ⟨Fin.append x (F *ᵥ x), ?_, ?_⟩
    · change Fin.append x (F *ᵥ x) ∈ integralSpan A
      rwa [hspan]
    · funext i
      exact Fin.append_left _ _ _
  let b := Module.Basis.ofSpan ht
  let e := (Pi.basisFun ℚ (Fin 3)).indexEquiv b
  have hex (j : Fin 3) : ∃ a ∈ A, firstHalf (liftQ a) = b (e j) := by
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := Module.Basis.ofSpan_subset ht (Set.mem_range_self (e j))
    exact ⟨a, ha, h⟩
  choose v hv hvb using hex
  let B : Mat₃ ℤ := Matrix.of fun i j => v j (i.castAdd 3)
  let D : Mat₃ ℤ := Matrix.of fun i j => v j (i.natAdd 3)
  let f := Int.castRingHom ℚ
  have hcol (j : Fin 3) : (B.map f).col j = b (e j) := hvb j
  have hind : LinearIndependent ℚ (B.map f).col := by
    rw [funext hcol]
    exact b.linearIndependent.comp e e.injective
  have hdetQ := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hind)).ne_zero
  have hdet : B.det ≠ 0 := by
    intro h
    apply hdetQ
    change (f.mapMatrix B).det = 0
    rw [← f.map_det B, h, map_zero]
  have hFD : F * B.map f = D.map f := by
    ext i j
    have hm : liftQ (v j) ∈ graph F :=
      hspan ▸ Submodule.subset_span (Set.mem_image_of_mem liftQ (hv j))
    exact congrFun ((mem_graph_iff F _).mp hm).symm i
  change F * f.mapMatrix B = f.mapMatrix D at hFD
  refine ⟨B.det, D * B.adjugate, hdet, ?_, ?_⟩
  · change (B.det : ℚ) • F = f.mapMatrix (D * B.adjugate)
    rw [map_mul, f.map_adjugate, ← hFD, Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one, ← f.map_det B]
    rfl
  · rw [Int.cast_det]
    exact abs_det_three_le fun i j => by simpa [B] using hA (v j) (hv j) (i.castAdd 3)

/-- Proposition 2.6(3), primitive integral representative. -/
theorem det_le_of_graph_span {M : Mat₂ ℤ} (hp : Primitive M) (hM : 0 < M.det)
    {A : Set (Fin 6 → ℤ)} {ω : ℝ} (hspan : integralSpan A = graph (phi M))
    (hA : ∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) :
    (M.det : ℝ) ≤ 3 * Real.sqrt 3 * ω^3 := by
  obtain ⟨q, C, hq, hC, hb⟩ := denominator_of_graph_span hspan hA
  have hd := det_dvd_denominator hp hM.ne' hC
  have habs : M.det ≤ |q| :=
    Int.le_of_dvd (abs_pos.mpr hq) ((dvd_abs _ _).mpr hd)
  exact le_trans (by exact_mod_cast habs : (M.det : ℝ) ≤ |(q : ℝ)|) hb

/-- Clear rational denominators and remove the common integral content. -/
theorem exists_primitive_representative (g : Mat₂ ℚ) (hg : 0 < g.det) :
    ∃ (M : Mat₂ ℤ) (t : ℚ), Primitive M ∧ 0 < M.det ∧ t ≠ 0 ∧
      g = t • M.map (Int.castRingHom ℚ) := by
  classical
  obtain ⟨k, hk⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : Fin 2 × Fin 2 => g ij.1 ij.2)
  choose z hz using hk
  obtain ⟨m, hm, hm1⟩ := Finset.extract_gcd z Finset.univ_nonempty
  let M : Mat₂ ℤ := Matrix.of fun i j => m (i, j)
  let t : ℚ := (Finset.univ.gcd z : ℤ) / (k.val : ℚ)
  have hk0 : (k.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero k.property
  have heq : g = t • M.map (Int.castRingHom ℚ) := by
    ext i j
    have hz' : (z (i,j) : ℚ) = (k.val : ℚ) * g i j := by
      simpa [zsmul_eq_mul] using hz (i,j)
    have hm' := congrArg (Int.cast : ℤ → ℚ) (hm (i,j) (Finset.mem_univ _))
    change g i j = ((Finset.univ.gcd z : ℤ) / (k.val : ℚ)) * (m (i,j) : ℚ)
    push_cast at hm' ⊢
    field_simp
    linarith only [hz', hm']
  have ht : t ≠ 0 := by
    intro ht
    rw [heq, ht, zero_smul, Matrix.det_zero] at hg
    exact lt_irrefl _ hg
  have hp : Primitive M := by
    let d := Finset.univ.gcd (fun ij : Fin 2 × Fin 2 => (m ij).natAbs)
    change d = 1
    apply Nat.dvd_one.mp
    apply Int.natCast_dvd_natCast.mp
    have hd : (d : ℤ) ∣ Finset.univ.gcd m := Finset.dvd_gcd fun ij hij =>
      Int.natCast_dvd.mpr (Finset.gcd_dvd hij)
    simpa [hm1] using hd
  have hdet : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := (Int.cast_det M).symm
  rw [heq, Matrix.det_smul, Fintype.card_fin, hdet] at hg
  exact ⟨M, t, hp, by exact_mod_cast pos_of_mul_pos_right hg (sq_nonneg t), ht, heq⟩

theorem sl₂_injective : Function.Injective sl₂ := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun T : Mat₂ ℚ => T 0 0) h
  · exact congrArg (fun T : Mat₂ ℚ => T 0 1) h
  · exact congrArg (fun T : Mat₂ ℚ => T 1 0) h

/-- The full rational-input transfer, using the graph of actual matrix conjugation. -/
theorem exists_primitive_isogeny_of_graph_span (g : Mat₂ ℚ) (hg : 0 < g.det)
    {A : Set (Fin 6 → ℤ)} {ω : ℝ} (hA : ∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω)
    (hspan : ∀ v, v ∈ integralSpan A ↔
      sl₂ (fun i : Fin 3 => v (i.natAdd 3)) =
        g * sl₂ (fun i : Fin 3 => v (i.castAdd 3)) * g⁻¹) :
    ∃ (M : Mat₂ ℤ) (t : ℚ), Primitive M ∧ 0 < M.det ∧ t ≠ 0 ∧
      g = t • M.map (Int.castRingHom ℚ) ∧
      (∀ x, sl₂ (phi M *ᵥ x) = g * sl₂ x * g⁻¹) ∧
      (M.det : ℝ) ≤ 3 * Real.sqrt 3 * ω ^ 3 ∧ 3 * Real.sqrt 3 * ω ^ 3 < 6 * ω ^ 3 := by
  obtain ⟨M, t, hp, hM, ht, heq⟩ := exists_primitive_representative g hg
  have hdet : (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
    have e : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := (Int.cast_det M).symm
    rw [e]
    exact_mod_cast hM.ne'
  have hconj (x) : sl₂ (phi M *ᵥ x) = g * sl₂ x * g⁻¹ := by
    let _ := invertibleOfNonzero ht
    rw [phi_conjugation, heq, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, invOf_mul_self, one_smul]
  have hgraph : integralSpan A = graph (phi M) := by
    ext v
    rw [hspan, mem_graph_iff, ← hconj]
    exact sl₂_injective.eq_iff
  have hb := det_le_of_graph_span hp hM hgraph hA
  have hpos : 0 < 3 * Real.sqrt 3 * ω^3 := lt_of_lt_of_le (by exact_mod_cast hM) hb
  have hc : 0 < ω^3 := pos_of_mul_pos_right hpos (by positivity)
  have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact ⟨M, t, hp, hM, ht, heq, hconj, hb, mul_lt_mul_of_pos_right (by linarith) hc⟩

end APZ.Isogeny
