/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.Definitions
public import APZ.Hadamard
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! Integral coordinates for the bounded spanning sets in Proposition 2.6. -/
@[expose] public section
noncomputable section

namespace APZ

open Matrix Module
open scoped BigOperators

/-- The rational span occurring in the definition of `ComplexityAtMost`. -/
def integerSpan {n : ℕ} (A : Set (Fin n → ℤ)) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)

private theorem select_columns {ι : Type*} {n r : ℕ} (v : ι → Fin n → ℚ)
    (hr : finrank ℚ (Submodule.span ℚ (Set.range v)) = r) :
    ∃ pick : Fin r ↪ ι, LinearIndependent ℚ (v ∘ pick) ∧
      Submodule.span ℚ (Set.range (v ∘ pick)) = Submodule.span ℚ (Set.range v) := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ v
  let := @Fintype.ofFinite κ hi.finite_of_isNoetherian
  have hc : Fintype.card κ = r := by rw [← finrank_span_eq_card hi, hs, hr]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, hi.comp e e.injective, ?_⟩
  change Submodule.span ℚ (Set.range ((v ∘ a) ∘ e)) = _
  rwa [e.surjective.range_comp]

/-- Select input coordinates and a single positive denominator that reconstruct every
coordinate of every point of a bounded rational graph. The coordinates of the
integer reconstruction matrix have the same Hadamard bound as the denominator. -/
theorem bounded_graph_coordinates {n m r : ℕ} (A : Set (Fin n → ℤ)) (src : Fin m → Fin n)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (hr : finrank ℚ (integerSpan A) = r)
    (hg : Set.InjOn (fun x : Fin n → ℚ => x ∘ src) (integerSpan A)) :
    ∃ (p : Fin r ↪ Fin m) (q : ℕ) (C : Matrix (Fin n) (Fin r) ℤ),
      0 < q ∧ (q : ℝ) ≤ (Real.sqrt r * ω)^r ∧
      (∀ i j, |(C i j : ℝ)| ≤ (Real.sqrt r * ω)^r) ∧
      ∀ x ∈ integerSpan A, ∀ i, (q : ℚ) * x i = ∑ j, (C i j : ℚ) * x (src (p j)) := by
  classical
  let v (a : A) (i : Fin n) : ℚ := a.val i
  have hs : Submodule.span ℚ (Set.range v) = integerSpan A := by
    rw [integerSpan, Set.image_eq_range]
  obtain ⟨a, hi, hspan⟩ := select_columns v (hs ▸ hr)
  let V : Matrix (Fin m) (Fin r) ℚ := of fun i j => v (a j) (src i)
  have hproj : LinearIndependent ℚ V.col := by
    apply hi.map_injOn (LinearMap.funLeft ℚ ℚ src)
    rw [hspan, hs]
    exact hg
  have hrows : finrank ℚ (Submodule.span ℚ (Set.range V.row)) = r := by
    rw [← V.rank_eq_finrank_span_row, V.rank_eq_finrank_span_cols, finrank_span_eq_card hproj,
      Fintype.card_fin]
  obtain ⟨p, hp, -⟩ := select_columns V.row hrows
  let B : Matrix (Fin r) (Fin r) ℤ := of fun i j => (a j).val (src (p i))
  let Y (i : Fin n) (j : Fin r) : ℤ := (a j).val i
  have hdet : B.det ≠ 0 := by
    have hiB : LinearIndependent ℚ (B.map (fun z => (z : ℚ))).row := hp
    have hd := ((B.map (fun z => (z : ℚ))).isUnit_iff_isUnit_det.mp
      (linearIndependent_row_iff_isUnit.mp hiB)).ne_zero
    rw [← Int.cast_det] at hd
    exact_mod_cast hd
  let D (i : Fin n) := cramer Bᵀ (Y i)
  have hB (i j) : |(B i j : ℝ)| ≤ ω := hA _ (a j).property _
  have hD (i j) : |(D i j : ℝ)| ≤ (Real.sqrt r * ω)^r := by
    change |((cramer Bᵀ (Y i) j : ℤ) : ℝ)| ≤ _
    rw [cramer_transpose_apply]
    apply abs_det_le_height _ hω
    intro k l
    rw [updateRow_apply]
    split
    · exact hA _ (a l).property _
    · exact hB _ _
  have hrec (x : Fin n → ℚ) (hx : x ∈ integerSpan A) (i : Fin n) :
      (B.det : ℚ) * x i = ∑ j, (D i j : ℚ) * x (src (p j)) := by
    rw [← hs, ← hspan] at hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    have he := congrFun (mulVec_cramer Bᵀ (Y i)) l
    change (∑ j, B j l * D i j) = Bᵀ.det * Y i l at he
    rw [det_transpose] at he
    have he' : (∑ j, (B j l : ℚ) * (D i j : ℚ)) = (B.det : ℚ) * (Y i l : ℚ) := by
      exact_mod_cast he
    change (B.det : ℚ) * (c l * (Y i l : ℚ)) = ∑ j, (D i j : ℚ) * (c l * (B j l : ℚ))
    calc
      _ = c l * ((B.det : ℚ) * (Y i l : ℚ)) := by ring
      _ = _ := by rw [← he', Finset.mul_sum]; congr 1; ext j; ring
  refine ⟨p, B.det.natAbs, (fun i j => B.det.sign * D i j), Int.natAbs_pos.mpr hdet, ?_, ?_, ?_⟩
  · simpa using abs_det_le_height B hω hB
  · intro i j
    rcases lt_or_gt_of_ne hdet with h | h <;> simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, hD]
  · intro x hx i
    have he := congrArg (fun z : ℚ => (B.det.sign : ℚ) * z) (hrec x hx i)
    simpa only [← mul_assoc, ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast,
      Finset.mul_sum] using he

/-- The basis-height clause of 2.6(1), simultaneously for all integral source
vectors of height at most `H`, and for all output coordinates. -/
theorem cramer_basis_transfer {n m r : ℕ} (A : Set (Fin n → ℤ)) (src : Fin m → Fin n)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (hr : finrank ℚ (integerSpan A) = r)
    (hg : Set.InjOn (fun x : Fin n → ℚ => x ∘ src) (integerSpan A)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Real.sqrt r * ω)^r ∧
      ∀ (H : ℝ) (w : Fin m → ℤ) (x : Fin n → ℚ), x ∈ integerSpan A →
        (∀ i, x (src i) = (w i : ℚ)) → (∀ i, |(w i : ℝ)| ≤ H) →
        ∃ z : Fin n → ℤ, (∀ i, (z i : ℚ) = q * x i) ∧
          ∀ i, |(z i : ℝ)| ≤ r * (Real.sqrt r * ω)^r * H := by
  obtain ⟨p, q, C, hq, hqB, hC, he⟩ := bounded_graph_coordinates A src hω hA hr hg
  refine ⟨q, hq, hqB, ?_⟩
  intro H w x hx hw hH
  refine ⟨fun i => ∑ j, C i j * w (p j), ?_, ?_⟩
  · intro i
    simp [he x hx i, hw]
  · intro i
    push_cast
    calc
      _ ≤ ∑ j, |(C i j : ℝ) * (w (p j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin r, (Real.sqrt r * ω)^r * H := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hC _ _) (hH _) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]

/-- Gram determinant under an integral change of columns, including singular forms. -/
theorem gram_det_change {R k : ℕ} (Q : Matrix (Fin R) (Fin R) ℤ)
    (U : Matrix (Fin R) (Fin k) ℤ) (P : Matrix (Fin k) (Fin k) ℤ) :
    ((U * P)ᵀ * Q * (U * P)).det = P.det ^ 2 * (Uᵀ * Q * U).det := by
  have he : (U * P)ᵀ * Q * (U * P) = Pᵀ * (Uᵀ * Q * U) * P := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [he, det_mul, det_mul, det_transpose]; ring

/-- The index in the Gram identity is the actual relative index of additive subgroups. -/
theorem gram_det_relIndex {R k : ℕ} (Q : Matrix (Fin R) (Fin R) ℤ)
    (N M : AddSubgroup (Fin R → ℤ)) (h : N ≤ M)
    (b : Basis (Fin k) ℤ N.toIntSubmodule) (u : Basis (Fin k) ℤ M.toIntSubmodule) :
    let W : Matrix (Fin R) (Fin k) ℤ := of fun i j => (b j).val i
    let U : Matrix (Fin R) (Fin k) ℤ := of fun i j => (u j).val i
    |(Wᵀ * Q * W).det| = (N.relIndex M : ℤ)^2 * |(Uᵀ * Q * U).det| := by
  classical
  intro W U
  let v (i : Fin k) : M.toIntSubmodule := ⟨(b i).val, h (b i).property⟩
  let P := u.toMatrix v
  have hem : U * P = W := by
    ext i j
    have hh := congrArg (fun z : M.toIntSubmodule => z.val i) (u.sum_toMatrix_smul_self v j)
    change (∑ l, (u l).val i * P l j) = (v j).val i
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hh
  have hind : N.relIndex M = P.det.natAbs := N.relIndex_eq_natAbs_det M h b u
  rw [← hem, gram_det_change, hind, abs_mul, abs_pow, Int.natCast_natAbs]

private theorem abs_int_dot_le {k : ℕ} (u v : Fin k → ℤ) {a b : ℝ}
    (ha : 0 ≤ a) (hu : ∀ i, |(u i : ℝ)| ≤ a) (hv : ∀ i, |(v i : ℝ)| ≤ b) :
    |((u ⬝ᵥ v : ℤ) : ℝ)| ≤ k * a * b := by
  unfold dotProduct
  push_cast
  calc
    _ ≤ ∑ i, |(u i : ℝ) * (v i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, a * b := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (hu i) (hv i) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

/-- The rank-sensitive Gram bound in the proof of (2.12). -/
theorem gram_det_height {R k : ℕ} (Q : Matrix (Fin R) (Fin R) ℤ)
    (W : Matrix (Fin R) (Fin k) ℤ) {q₀ H : ℝ} (hq : 0 ≤ q₀) (hh : 0 ≤ H)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ q₀) (hW : ∀ i j, |(W i j : ℝ)| ≤ H) :
    |((Wᵀ * Q * W).det : ℝ)| ≤ (Real.sqrt k * ((R : ℝ)^2 * q₀ * H^2))^k := by
  have h1 (i j) : |((Wᵀ * Q) i j : ℝ)| ≤ R * H * q₀ :=
    abs_int_dot_le _ _ hh (fun a => hW a i) (fun a => hQ a j)
  apply abs_det_le_height _ (by positivity)
  intro i j
  calc
    _ ≤ R * (R * H * q₀) * H := abs_int_dot_le _ _ (by positivity) (h1 i) (fun a => hW a j)
    _ = _ := by ring

/-- Common rational kernel of a collection of integral rows. -/
def rowKernel {R : ℕ} (A : Set (Fin R → ℤ)) : Submodule ℚ (Fin R → ℚ) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin ℚ ℚ) (integerSpan A)

theorem rowKernel_finrank {R : ℕ} (A : Set (Fin R → ℤ)) :
    finrank ℚ (rowKernel A) = R - finrank ℚ (integerSpan A) := by
  rw [rowKernel, LinearMap.BilinForm.finrank_orthogonal]
  · simp
  ·
    constructor
    · intro x h
      ext i
      simpa using h (Pi.single i 1)
    · intro x h
      ext i
      simpa using h (Pi.single i 1)

/-- A full rational basis of the common kernel, consisting of small integral vectors.
The `t = 0` and `t = R` cases use the same construction. -/
theorem bounded_kernel_generators {R t : ℕ} (A : Set (Fin R → ℤ)) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ B) (ht : finrank ℚ (integerSpan A) = t) :
    ∃ W : Matrix (Fin R) (Fin (R-t)) ℤ,
      (∀ i j, |(W i j : ℝ)| ≤ (Real.sqrt t * B)^t) ∧
      LinearIndependent ℚ (W.map (fun z => (z : ℚ))).col ∧
      Submodule.span ℚ (Set.range (W.map (fun z => (z : ℚ))).col) = rowKernel A := by
  classical
  obtain ⟨p, q, C, hq, hqb, hc, hrec⟩ := bounded_graph_coordinates A id hB hA ht
    (fun _ _ _ _ h => h)
  let F := (Set.range p)ᶜ
  have hcard : Fintype.card F = R-t := by
    dsimp only [F]; rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  let f := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin t ⊕ Fin (R-t) ≃ Fin R :=
    ((Equiv.ofInjective p p.injective).sumCongr f).trans (Equiv.Set.sumCompl (Set.range p))
  let W : Matrix (Fin R) (Fin (R-t)) ℤ := of fun i j =>
    Sum.elim (fun l => -C (f j).val l) (Pi.single j (q : ℤ)) (e.symm i)
  have hl (l : Fin t) : e (.inl l) = p l := rfl
  have hr (l : Fin (R-t)) : e (.inr l) = (f l).val := rfl
  have wl (l j) : W (e (.inl l)) j = -C (f j).val l := by simp [W]
  have wr (l j) : W (e (.inr l)) j = (if l = j then (q : ℤ) else 0) := by
    simp [W, Pi.single_apply]
  let V := (W.map (fun z => (z : ℚ))).col
  have hi : LinearIndependent ℚ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hz j
    have hh := congrFun hz (e (.inr j))
    simpa [V, Matrix.col, Finset.sum_apply, wr, mul_ite, ne_of_gt hq, eq_comm] using hh
  refine ⟨W, ?_, hi, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · intro i j
    obtain ⟨l, rfl⟩ := e.surjective i
    cases l with
    | inl k => simpa [wl] using hc (f j).val k
    | inr k => rw [wr]; split <;> simp [hqb, hB, pow_nonneg, mul_nonneg, Real.sqrt_nonneg]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ∀ x ∈ integerSpan A, x ⬝ᵥ V j = 0
    intro x hx
    rw [dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
    change (∑ l, x (e (.inl l)) * (W (e (.inl l)) j : ℚ)) +
      (∑ l, x (e (.inr l)) * (W (e (.inr l)) j : ℚ)) = 0
    simp only [wl, wr]
    simp [mul_ite, hl, hr, eq_comm]
    have he := hrec x hx (f j).val
    simp only [id_eq] at he
    linear_combination (norm := (simp only [mul_comm]; ring)) -he
  · rw [finrank_span_eq_card hi, Fintype.card_fin, rowKernel_finrank, ht]

/-- The integral points of a rational subspace, in the ambient integral basis. -/
def integralPoints {R : ℕ} (U : Submodule ℚ (Fin R → ℚ)) : Submodule ℤ (Fin R → ℤ) :=
  (U.restrictScalars ℤ).comap (LinearMap.pi fun i =>
    (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.proj i))

private theorem gram_le_of_independent_columns {R k : ℕ} (Q : Matrix (Fin R) (Fin R) ℤ)
    (M : Submodule ℤ (Fin R → ℤ)) (b : Basis (Fin k) ℤ M) (W : Matrix (Fin R) (Fin k) ℤ)
    (hw : ∀ j, W.col j ∈ M) (hi : LinearIndependent ℚ (W.map (fun z => (z : ℚ))).col) :
    let U : Matrix (Fin R) (Fin k) ℤ := of fun i j => (b j).val i
    |(Uᵀ * Q * U).det| ≤ |(Wᵀ * Q * W).det| := by
  intro U
  let w (j : Fin k) : M := ⟨W.col j, hw j⟩
  let P := b.toMatrix w
  have hem : U * P = W := by
    ext i j
    have hh := congrArg (fun z : M => z.val i) (b.sum_toMatrix_smul_self w j)
    change (∑ l, (b l).val i * P l j) = (w j).val i
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hh
  let f := Int.castRingHom ℚ
  have hp : Function.Injective (P.map f).mulVec := by
    intro x y h
    apply (mulVec_injective_iff.mpr hi)
    change (W.map f) *ᵥ x = (W.map f) *ᵥ y
    rw [← hem, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, h]
  have hd := ((P.map f).isUnit_iff_isUnit_det.mp (mulVec_injective_iff_isUnit.mp hp)).ne_zero
  change (P.map (fun z => (z : ℚ))).det ≠ 0 at hd
  rw [← Int.cast_det] at hd
  have hd' : P.det ≠ 0 := by exact_mod_cast hd
  rw [← hem, gram_det_change, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by have := abs_pos.mpr hd'; omega))

private theorem uniform_gram_bound {R t k : ℕ} {B q₀ : ℝ} (hR : 1 ≤ R) (ht : t ≤ R)
    (hk : k ≤ R) (hB : 1 ≤ B) (hq : 1 ≤ q₀) :
    (Real.sqrt k * ((R : ℝ)^2 * q₀ * ((Real.sqrt t * B)^t)^2))^k ≤
      (R : ℝ)^(R^2 + 3*R) * q₀^R * B^(2*R^2) := by
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hs : Real.sqrt (R : ℝ) ≤ R := Real.sqrt_le_self_iff.mpr (.inr hR')
  have h1 : 1 ≤ Real.sqrt (R : ℝ) * B := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr hR') hB
  have ht' : (Real.sqrt t * B)^t ≤ (Real.sqrt R * B)^R := by
    apply le_trans _ (pow_le_pow_right₀ h1 ht)
    gcongr
  have hk' : Real.sqrt k ≤ (R : ℝ) := (Real.sqrt_le_sqrt (by exact_mod_cast hk)).trans hs
  have h2 : 1 ≤ (R : ℝ) * ((R : ℝ)^2 * q₀ * ((Real.sqrt R * B)^R)^2) := by
    exact one_le_mul_of_one_le_of_one_le hR' (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR') hq) (one_le_pow₀ (one_le_pow₀ h1)))
  calc
    _ ≤ ((R : ℝ) * ((R : ℝ)^2 * q₀ * ((Real.sqrt R * B)^R)^2))^k := by gcongr
    _ ≤ _ := (pow_le_pow_right₀ h2 hk).trans_eq (by
      rw [show ((Real.sqrt R * B)^R)^2 = ((R : ℝ) * B^2)^R by
        rw [← pow_mul, Nat.mul_comm, pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
      simp only [mul_pow, ← pow_mul, pow_add]
      ring_nf)

/-- Equation (2.12) for the primitive common integral kernel of arbitrary bounded
integer equations, in a basis of that kernel. -/
theorem fixed_kernel_discriminant {R t : ℕ} (A : Set (Fin R → ℤ)) (Q : Matrix (Fin R) (Fin R) ℤ)
    {B q₀ : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (hq : 1 ≤ q₀)
    (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ B) (hQ : ∀ i j, |(Q i j : ℝ)| ≤ q₀)
    (ht : finrank ℚ (integerSpan A) = t) (b : Basis (Fin (R-t)) ℤ (integralPoints (rowKernel A))) :
    let U : Matrix (Fin R) (Fin (R-t)) ℤ := of fun i j => (b j).val i
    |((Uᵀ * Q * U).det : ℝ)| ≤ (R : ℝ)^(R^2 + 3*R) * q₀^R * B^(2*R^2) := by
  intro U
  obtain ⟨W, hw, hi, hs⟩ := bounded_kernel_generators A (by linarith) hA ht
  have hmem (j) : W.col j ∈ integralPoints (rowKernel A) := by
    change (W.map (fun z => (z : ℚ))).col j ∈ rowKernel A
    rw [← hs]; exact Submodule.subset_span (Set.mem_range_self _)
  have hle := gram_le_of_independent_columns Q _ b W hmem hi
  have htR : t ≤ R := by
    simpa [← ht] using Submodule.finrank_le (integerSpan A)
  calc
    _ ≤ |((Wᵀ * Q * W).det : ℝ)| := by exact_mod_cast hle
    _ ≤ _ := (gram_det_height Q W (by linarith) (by positivity) hQ hw).trans
      (uniform_gram_bound hR htR (Nat.sub_le ..) hB hq)

/-- Rows of the matrices obtained by evaluating the bounded integral Lie generators
in an integral matrix representation with basis matrices `E`. -/
def actionRows {n R : ℕ} (A : Set (Fin n → ℤ)) (E : Fin n → Matrix (Fin R) (Fin R) ℤ) :
    Set (Fin R → ℤ) :=
  {v | ∃ a ∈ A, ∃ i, v = fun k => ∑ j, a j * E j i k}

theorem actionRows_height {n R : ℕ} (A : Set (Fin n → ℤ)) (E : Fin n → Matrix (Fin R) (Fin R) ℤ)
    {β ω : ℝ} (hβ : 0 ≤ β) (hE : ∀ j i k, |(E j i k : ℝ)| ≤ β)
    (hA : ∀ a ∈ A, ∀ j, |(a j : ℝ)| ≤ ω) :
    ∀ v ∈ actionRows A E, ∀ k, |(v k : ℝ)| ≤ n * β * ω := by
  rintro _ ⟨a, ha, i, rfl⟩ k
  simpa only [dotProduct, mul_comm (a _) _] using
    abs_int_dot_le (fun j => E j i k) a hβ (fun j => hE j i k) (hA a ha)

private theorem span_le_ker_iff_intGenerators {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (A : Set (Fin n → ℤ)) (f : (Fin n → ℚ) →ₗ[ℚ] V) :
    integerSpan A ≤ LinearMap.ker f ↔ ∀ a ∈ A, f (fun j => (a j : ℚ)) = 0 := by
  rw [integerSpan, Submodule.span_le]
  exact Set.image_subset_iff

/-- The stacked integral equations cut out exactly the simultaneous fixed space
for all rational linear combinations in the Appendix A span. -/
theorem mem_rowKernel_actionRows_iff {n R : ℕ} (A : Set (Fin n → ℤ))
    (E : Fin n → Matrix (Fin R) (Fin R) ℤ) (w : Fin R → ℚ) :
    w ∈ rowKernel (actionRows A E) ↔ ∀ x ∈ integerSpan A, ∀ i,
      ∑ j, x j * ((E j).map (fun z => (z : ℚ)) *ᵥ w) i = 0 := by
  let f := (dotProductBilin ℚ ℚ : LinearMap.BilinForm ℚ (Fin R → ℚ)).flip w
  change integerSpan (actionRows A E) ≤ LinearMap.ker f ↔ _
  rw [span_le_ker_iff_intGenerators]
  let G : Matrix (Fin R) (Fin n) ℚ := of fun i j => ((E j).map (fun z => (z : ℚ)) *ᵥ w) i
  have hG : (∀ x ∈ integerSpan A, ∀ i, ∑ j, x j * ((E j).map (fun z => (z : ℚ)) *ᵥ w) i = 0) ↔
      integerSpan A ≤ LinearMap.ker G.mulVecLin := by
    simp only [IsConcreteLE.le_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff,
      Pi.zero_apply, Matrix.mulVec, dotProduct, G, Matrix.of_apply, mul_comm]
  rw [hG, span_le_ker_iff_intGenerators]
  have he (a : Fin n → ℤ) (i : Fin R) :
      f (fun k => ((∑ j, a j * E j i k : ℤ) : ℚ)) = (G.mulVecLin (fun j => (a j : ℚ))) i := by
    change (∑ k, ((∑ j, a j * E j i k : ℤ) : ℚ) * w k) = ∑ j, (∑ k, (E j i k : ℚ) * w k) * a j
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  constructor
  · intro h a ha
    ext i
    exact (he a i).symm.trans (h _ ⟨a, ha, i, rfl⟩)
  · rintro h _ ⟨a, ha, i, rfl⟩
    rw [he, h a ha]; rfl

/-- In full source rank the standard-coordinate numerator matrix needs only a
single replacement determinant per entry. -/
theorem cramer_standard_matrix {n m : ℕ} (A : Set (Fin n → ℤ)) (src : Fin m → Fin n)
    {ω : ℝ} (hω : 0 ≤ ω) (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (hr : finrank ℚ (integerSpan A) = m)
    (hg : Set.InjOn (fun x : Fin n → ℚ => x ∘ src) (integerSpan A)) :
    ∃ (q : ℕ) (M : Matrix (Fin n) (Fin m) ℤ),
      0 < q ∧ (q : ℝ) ≤ (Real.sqrt m * ω)^m ∧
      (∀ i j, |(M i j : ℝ)| ≤ (Real.sqrt m * ω)^m) ∧
      ∀ x ∈ integerSpan A, (q : ℚ) • x = M.map (fun z => (z : ℚ)) *ᵥ (x ∘ src) := by
  obtain ⟨p, q, C, hq, hb, hc, he⟩ := bounded_graph_coordinates A src hω hA hr hg
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp p.injective)
  refine ⟨q, C.submatrix id e.symm, hq, hb, fun i j => hc i (e.symm j), ?_⟩
  intro x hx
  ext i
  change (q : ℚ) * x i = ∑ j, (C i (e.symm j) : ℚ) * x (src j)
  rw [he x hx i, ← e.sum_comp (fun j => (C i (e.symm j) : ℚ) * x (src j))]
  simp [e]

/-- The integral fixed lattice has the expected rank. This also supplies the
finite basis index used by `fixed_kernel_discriminant`. -/
theorem integral_rowKernel_finrank {R t : ℕ} (A : Set (Fin R → ℤ)) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ B) (ht : finrank ℚ (integerSpan A) = t) :
    finrank ℤ (integralPoints (rowKernel A)) = R-t := by
  classical
  let U := rowKernel A
  let M := integralPoints U
  let f : M →ₗ[ℤ] U :=
    { toFun := fun w => ⟨fun i => ((w.val i : ℤ) : ℚ), w.property⟩
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro z x; ext i; simp }
  have hf : Function.Injective f := by
    intro x y h
    ext i
    have he : ((x.val i : ℤ) : ℚ) = ((y.val i : ℤ) : ℚ) := congrArg (fun z : U => z.val i) h
    exact_mod_cast he
  let b := Module.finBasis ℤ M
  have hli := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf))
  have hdim : finrank ℚ U = R-t := (rowKernel_finrank A).trans (by rw [ht])
  apply le_antisymm
  · simpa only [Fintype.card_fin, hdim] using hli.fintype_card_le_finrank
  · obtain ⟨W, _, hi, hs⟩ := bounded_kernel_generators A hB hA ht
    have hm (j) : W.col j ∈ M := by
      change (W.map (fun z => (z : ℚ))).col j ∈ rowKernel A
      rw [← hs]; exact Submodule.subset_span (Set.mem_range_self _)
    let w (j) : M := ⟨W.col j, hm j⟩
    have hw : LinearIndependent ℤ w := LinearIndependent.of_comp
      ((U.subtype.restrictScalars ℤ).comp f) (hi.restrict_scalars' ℤ)
    simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank

/-- Orthogonal discriminant transfer (2.12), on the saturated integral fixed
lattice for the action of the bounded Appendix A generators. -/
theorem orthogonal_fixed_discriminant {n R t : ℕ} (A : Set (Fin n → ℤ))
    (E : Fin n → Matrix (Fin R) (Fin R) ℤ) (Q : Matrix (Fin R) (Fin R) ℤ)
    {ω β q₀ : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ (n : ℝ)*β*ω) (hβ : 0 ≤ β) (hq : 1 ≤ q₀)
    (hA : ∀ a ∈ A, ∀ j, |(a j : ℝ)| ≤ ω) (hE : ∀ j i k, |(E j i k : ℝ)| ≤ β)
    (hQ : ∀ i j, |(Q i j : ℝ)| ≤ q₀) (ht : finrank ℚ (integerSpan (actionRows A E)) = t)
    (b : Basis (Fin (R-t)) ℤ (integralPoints (rowKernel (actionRows A E)))) :
    let U : Matrix (Fin R) (Fin (R-t)) ℤ := of fun i j => (b j).val i
    |((Uᵀ * Q * U).det : ℝ)| ≤ (R : ℝ)^(R^2 + 3*R) * q₀^R * ((n : ℝ)*β*ω)^(2*R^2) :=
  fixed_kernel_discriminant _ Q hR hB hq (actionRows_height A E hβ hE hA) hQ ht b

/-- Extraction directly from the vendored complexity predicate: the same bounded
witness recovers the special set, a full family of integral fixed vectors, and
the discriminant bound for every integral basis of its primitive fixed lattice. -/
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
  obtain ⟨A, ha, hLie, hOrbit⟩ := hS
  have ha' : ∀ a ∈ A, ∀ j, |(a j : ℝ)| ≤ ω := by simpa using ha
  refine ⟨A, ha', hLie, hOrbit, ?_⟩
  dsimp only
  let t := finrank ℚ (integerSpan (actionRows A E))
  have hrow := actionRows_height A E hβ hE ha'
  have hdim := integral_rowKernel_finrank (actionRows A E) (zero_le_one.trans hB) hrow (t := t) rfl
  refine ⟨hdim, ?_, orthogonal_fixed_discriminant A E Q hR hB hβ hq ha' hE hQ rfl⟩
  obtain ⟨W, hw, hi, hs⟩ := bounded_kernel_generators _ (zero_le_one.trans hB) hrow (t := t) rfl
  refine ⟨W, fun i j => (hw i j).trans ?_, hi, hs⟩
  have ht : t ≤ R := by simpa [t] using Submodule.finrank_le (integerSpan (actionRows A E))
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  apply le_trans _ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hR') hB) ht)
  gcongr

/-- Proposition 2.6(1), basis-height clause, for an actual linear map on a
subspace. The one denominator works even if the height bound and input vary. -/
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
  let g : U →ₗ[ℚ] (Fin (m+n) → ℚ) :=
    { toFun := fun u => Fin.append u.val (φ u)
      map_add' := by intro x y; ext i; cases i using Fin.addCases <;> simp
      map_smul' := by intro c x; ext i; cases i using Fin.addCases <;> simp }
  have hinj : Function.Injective g := by
    intro x y h
    ext i
    simpa [g] using congrFun h (Fin.castAdd n i)
  have hsp : integerSpan A = LinearMap.range g := SetLike.coe_injective hgraph
  have hp : Set.InjOn (fun x : Fin (m+n) → ℚ => x ∘ Fin.castAdd n) (integerSpan A) := by
    rw [hsp]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    apply congrArg g
    ext i
    simpa [g, Function.comp_def] using congrFun h i
  obtain ⟨q, hq, hbound, he⟩ := cramer_basis_transfer A (Fin.castAdd n) hω ha
    (hsp ▸ LinearMap.finrank_range_of_inj hinj) hp
  refine ⟨q, hq, hbound, ?_⟩
  intro H w hw hh
  let u : U := ⟨_, hw⟩
  have hu : g u ∈ integerSpan A := hsp ▸ LinearMap.mem_range_self g u
  obtain ⟨z, hz, hzb⟩ := he H w (g u) hu (by simp [u, g]) hh
  exact ⟨fun i => z (Fin.natAdd m i), fun i => by simpa [g, u] using hz (Fin.natAdd m i),
    fun i => hzb (Fin.natAdd m i)⟩

/-- A full graph with determinant ±1 gives the *same* small denominator for the
map and its inverse. This is the denominator needed in Hecke conjugation. -/
theorem hecke_graph_denominator {n : ℕ} (φ : GL (Fin n) ℚ) (A : Set (Fin (n+n) → ℤ))
    {ω : ℝ} (hω : 0 ≤ ω) (ha : ∀ a ∈ A, ∀ i, |(a i : ℝ)| ≤ ω)
    (hg : (integerSpan A : Set (Fin (n+n) → ℚ)) =
      Set.range (fun x => Fin.append x (φ.val *ᵥ x)))
    (hu : φ.val.det = 1 ∨ φ.val.det = -1) :
    ∃ (q : ℕ) (M N : Matrix (Fin n) (Fin n) ℤ), 0 < q ∧ (q : ℝ) ≤ (Real.sqrt n * ω)^n ∧
      (q : ℚ) • φ.val = M.map (Int.castRingHom ℚ) ∧
      (q : ℚ) • (φ⁻¹).val = N.map (Int.castRingHom ℚ) ∧
      (∀ i j, |(M i j : ℝ)| ≤ (Real.sqrt n * ω)^n) ∧
      (∀ i j, |(N i j : ℝ)| ≤ (Real.sqrt n * ω)^n) := by
  classical
  let f := Int.castRingHom ℚ
  let pr := LinearMap.funLeft ℚ ℚ (Fin.castAdd n : Fin n → Fin (n+n))
  let lift (a : Fin (n+n) → ℤ) (i : Fin (n+n)) : ℚ := a i
  let v (a : A) := pr (lift a.val)
  have htop : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply top_unique
    intro x _
    have h : Fin.append x (φ.val *ᵥ x) ∈ integerSpan A := by
      change _ ∈ (integerSpan A : Set (Fin (n+n) → ℚ)); rw [hg]; exact Set.mem_range_self x
    have hm : x ∈ (integerSpan A).map pr := ⟨_, h, by ext i; exact Fin.append_left _ _ _⟩
    have hv : Set.range v = pr '' (lift '' A) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨_, ⟨_, a.property, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    rwa [hv, ← Submodule.map_span]
  obtain ⟨a, hi, _⟩ := select_columns v (r := n) (by rw [htop]; simp)
  let B : Matrix (Fin n) (Fin n) ℤ := of fun i j => (a j).val (Fin.castAdd n i)
  let D : Matrix (Fin n) (Fin n) ℤ := of fun i j => (a j).val (Fin.natAdd n i)
  have hdet : B.det ≠ 0 := by
    have h : LinearIndependent ℚ (B.map f).col := hi
    have h' := ((B.map f).isUnit_iff_isUnit_det.mp (linearIndependent_col_iff_isUnit.mp h)).ne_zero
    change (f.mapMatrix B).det ≠ 0 at h'
    rw [← f.map_det] at h'
    exact fun hz => h' (by rw [hz, map_zero])
  have hFD : φ.val * f.mapMatrix B = f.mapMatrix D := by
    ext i j
    have h : lift (a j).val ∈ integerSpan A := Submodule.subset_span ⟨_, (a j).property, rfl⟩
    change _ ∈ (integerSpan A : Set (Fin (n+n) → ℚ)) at h
    rw [hg] at h
    obtain ⟨x, hx⟩ := h
    have h1 : (fun l => (B l j : ℚ)) = x := by
      ext l; exact (Fin.append_left x _ l).symm.trans (congrFun hx (Fin.castAdd n l)) |>.symm
    change (φ.val *ᵥ (fun l => (B l j : ℚ))) i = (D i j : ℚ)
    rw [h1, ← Fin.append_right x (φ.val *ᵥ x) i]
    exact congrFun hx (Fin.natAdd n i)
  have hDF : (φ⁻¹).val * f.mapMatrix D = f.mapMatrix B := by rw [← hFD, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
  have hclear (ψ : Matrix (Fin n) (Fin n) ℚ) (P S : Matrix (Fin n) (Fin n) ℤ)
      (hh : ψ * f.mapMatrix P = f.mapMatrix S) :
      (P.det.natAbs : ℚ) • ψ = f.mapMatrix (P.det.sign • (S * P.adjugate)) := by
    have hp : f.mapMatrix (S * P.adjugate) = (P.det : ℚ) • ψ := by
      rw [map_mul, f.map_adjugate, ← hh, Matrix.mul_assoc, Matrix.mul_adjugate,
        Matrix.mul_smul, Matrix.mul_one, ← f.map_det]; rfl
    have hs (z : ℤ) (X : Matrix (Fin n) (Fin n) ℤ) : f.mapMatrix (z • X) = (z : ℚ) • f.mapMatrix X := by
      ext i j; change ((z * X i j : ℤ) : ℚ) = (z : ℚ) * (X i j : ℚ); exact Int.cast_mul ..
    rw [hs, hp, smul_smul, ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
  have he := congrArg Matrix.det hFD
  rw [det_mul, ← f.map_det, ← f.map_det] at he
  have hd : D.det.natAbs = B.det.natAbs := by
    rcases hu with h | h
    · rw [h, one_mul] at he
      exact congrArg Int.natAbs ((Int.cast_injective (α := ℚ)) he.symm)
    · rw [h, neg_one_mul, ← map_neg] at he
      rw [(Int.cast_injective (α := ℚ)) he.symm, Int.natAbs_neg]
  have hb (i j) : |(B i j : ℝ)| ≤ ω := ha _ (a j).property _
  have hd' (i j) : |(D i j : ℝ)| ≤ ω := ha _ (a j).property _
  have hnum (P S : Matrix (Fin n) (Fin n) ℤ) (hp : ∀ i j, |(P i j : ℝ)| ≤ ω)
      (hs : ∀ i j, |(S i j : ℝ)| ≤ ω) (i j) :
      |(((P.det.sign • (S * P.adjugate)) i j : ℤ) : ℝ)| ≤ (Real.sqrt n * ω)^n := by
    have he : (S * P.adjugate) i j = cramer Pᵀ (S i) j := by
      rw [cramer_eq_adjugate_mulVec, ← adjugate_transpose]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hde : |(((S * P.adjugate) i j : ℤ) : ℝ)| ≤ (Real.sqrt n * ω)^n := by
      rw [he, cramer_transpose_apply]
      apply abs_det_le_height _ hω
      intro k l
      rw [updateRow_apply]; split
      · exact hs _ _
      · exact hp _ _
    change |((P.det.sign * (S * P.adjugate) i j : ℤ) : ℝ)| ≤ _
    rcases lt_trichotomy P.det 0 with h | h | h
    · simpa [Int.sign_eq_neg_one_of_neg h] using hde
    · simp [h]; positivity
    · simpa [Int.sign_eq_one_of_pos h] using hde
  refine ⟨_, _, _, Int.natAbs_pos.mpr hdet, ?_, hclear _ _ _ hFD, hd ▸ hclear _ _ _ hDF,
    hnum B D hb hd', hnum D B hd' hb⟩
  simpa using abs_det_le_height B hω hb

open PureShimura in
/-- Conjugating all adjoints preserves their trace pairing over the rationals. -/
theorem killing_preserved_of_intertwining {n : ℕ} (L : LieLattice n)
    (φ : GL (Fin n) ℚ) (hφ : ∀ x, φ.val * adjointMatrix L ℚ x =
      adjointMatrix L ℚ (φ.val *ᵥ x) * φ.val) :
    φ.valᵀ * killingMatrix L ℚ * φ.val = killingMatrix L ℚ := by
  let f := Int.castRingHom ℚ
  have hc (i : Fin n) : adjointMatrix L ℚ (φ.val.col i) =
      φ.val * f.mapMatrix (L.c i) * (φ⁻¹).val := by
    have h := hφ (Pi.single i 1)
    rw [mulVec_single_one] at h
    have hi : adjointMatrix L ℚ (Pi.single i 1) = f.mapMatrix (L.c i) := by
      simp [adjointMatrix, Pi.single_apply, ite_smul, f]
    rw [hi] at h
    rw [h, Matrix.mul_assoc, Units.mul_inv, mul_one]
  have ht (i j : Fin n) :
      ((L.c i).map (Int.cast : ℤ → ℚ) * (L.c j).map Int.cast).trace = killingMatrix L ℚ i j := by
    change (f.mapMatrix (L.c i) * f.mapMatrix (L.c j)).trace = f (L.c i * L.c j).trace
    rw [← map_mul, AddMonoidHom.map_trace]
    rfl
  ext i j
  calc
    _ = (adjointMatrix L ℚ (φ.val.col i) * adjointMatrix L ℚ (φ.val.col j)).trace := by
      simp only [adjointMatrix, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.col_apply, ht]
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_comm, mul_left_comm]
    _ = (f.mapMatrix (L.c i) * f.mapMatrix (L.c j)).trace := by
      rw [hc, hc]
      convert Matrix.trace_units_conj φ (f.mapMatrix (L.c i) * f.mapMatrix (L.c j)) using 1
      simp [Matrix.mul_assoc]
    _ = _ := ht i j

end APZ
