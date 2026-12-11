/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import APZ.DomainRank
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Complex.FiniteDimensional


/-! Petersson Gram matrices and change of frame (Proposition 2.4(1)). -/
@[expose] public section
noncomputable section
namespace APZ.PureShimura
open Matrix Complex
open scoped ComplexOrder

variable {n : ℕ} {L : LieLattice n} {J₀ J : Fin n → ℝ} {B : FrameMatrix L J₀}
variable {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : FrameMatrix L J₀ → ℂ}

/-- Complexifying a real positive definite matrix preserves strict positivity. -/
private lemma posDef_complexify {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosDef) :
    (A.map ofReal).PosDef := by
  open scoped MatrixOrder in
  let S := CFC.sqrt A
  have hS : S.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hA : Sᴴ * S = A := by rw [hS.eq]; exact CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg
  have hs : (S.map ofReal)ᴴ = Sᴴ.map ofReal := by ext i j; simp
  have hm : (S.map ofReal)ᴴ * S.map ofReal = A.map ofReal := by
    rw [hs, ← hA]
    exact (Matrix.map_mul (f := algebraMap ℝ ℂ)).symm
  have hps := posSemidef_conjTranspose_mul_self (S.map ofReal)
  rw [hm] at hps
  apply hps.posDef_iff_det_ne_zero.mpr
  change ((algebraMap ℝ ℂ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero (algebraMap ℝ ℂ)).mpr h.det_pos.ne'

theorem IsFrame.mulVec_injective (h : IsFrame L J₀ J B) :
    Function.Injective (Matrix.of B).mulVec := by
  rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span]
  simpa [Matrix.rank_eq_finrank_span_cols, Set.finrank] using h.2.2.symm

/-- On the +i frame columns, the complexified positive Cartan metric equals the Killing form. -/
theorem IsFrame.peterssonGram_posDef (h : IsFrame L J₀ J B) :
    ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).PosDef := by
  let A := adjointMatrix L ℝ J
  let D := A.map ofReal
  let K := killingMatrix L ℝ
  have hp : J ∈ periodPoints L := connectedComponentIn_subset _ _ h.1
  have hpos := posDef_complexify hp.2
  have hK : K.map ofReal = killingMatrix L ℂ := by ext i j; simp [K, killingMatrix]
  have h1 : D * Matrix.of B = I • Matrix.of B := h.2.1
  have h2 : D ^ 2 * Matrix.of B = -Matrix.of B := by
    rw [pow_two, Matrix.mul_assoc, h1, Matrix.mul_smul, h1, smul_smul, I_mul_I, neg_one_smul]
  have htheta : (1 + (2 : ℝ) • A ^ 2).map ofReal * Matrix.of B = -Matrix.of B := by
    rw [show (2 : ℝ) • A ^ 2 = A ^ 2 + A ^ 2 by rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]]
    change (algebraMap ℝ ℂ).mapMatrix (1 + (A ^ 2 + A ^ 2)) * Matrix.of B = _
    simp only [map_add, map_one, map_pow, Matrix.add_mul, Matrix.one_mul]
    change Matrix.of B + (D ^ 2 * Matrix.of B + D ^ 2 * Matrix.of B) = _
    rw [h2]; abel
  have heq : (-(K * (1 + (2 : ℝ) • A ^ 2))).map ofReal * Matrix.of B =
      killingMatrix L ℂ * Matrix.of B := by
    change (algebraMap ℝ ℂ).mapMatrix (-(K * (1 + (2 : ℝ) • A ^ 2))) * Matrix.of B = _
    change (algebraMap ℝ ℂ).mapMatrix (1 + (2 : ℝ) • A ^ 2) * Matrix.of B = _ at htheta
    change (algebraMap ℝ ℂ).mapMatrix K = _ at hK
    rw [map_neg, map_mul,
      Matrix.neg_mul, Matrix.mul_assoc, htheta, Matrix.mul_neg, neg_neg, hK]
  have hg := hpos.conjTranspose_mul_mul_same h.mulVec_injective
  change ((Matrix.of B)ᴴ * (-(K * (1 + (2 : ℝ) • A ^ 2))).map ofReal * Matrix.of B).PosDef at hg
  rwa [Matrix.mul_assoc, heq, ← Matrix.mul_assoc] at hg

variable (L J₀) in
def peterssonValue (k : ℕ) (f : FrameMatrix L J₀ → ℂ) (B : FrameMatrix L J₀) : ℝ :=
  ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k

theorem peterssonGram_det_mul (g : Matrix (Fin (complexDimension L J₀)) _ ℂ) :
    ((Matrix.of B * g)ᴴ * killingMatrix L ℂ * (Matrix.of B * g)).det =
      (‖g.det‖ ^ 2 : ℝ) * ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det := by
  rw [Matrix.conjTranspose_mul]
  rw [show gᴴ * (Matrix.of B)ᴴ * killingMatrix L ℂ * (Matrix.of B * g) =
      gᴴ * ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B) * g by simp [Matrix.mul_assoc]]
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem IsFrame.mul_right (h : IsFrame L J₀ J B)
    (g : Matrix (Fin (complexDimension L J₀)) _ ℂ) (hg : g.det ≠ 0) :
    IsFrame L J₀ J (Matrix.of B * g) := by
  refine ⟨h.1, ?_, ?_⟩
  · change _ * (Matrix.of B * g) = _
    rw [← Matrix.mul_assoc, h.2.1, Matrix.smul_mul]
    rfl
  · exact (Matrix.rank_mul_eq_left_of_det_ne_zero g _ hg).trans h.2.2

theorem IsForm.peterssonValue_mul (hf : IsForm L J₀ Γ k f) (h : IsFrame L J₀ J B)
    (g : Matrix (Fin (complexDimension L J₀)) _ ℂ) (hg : g.det ≠ 0) :
    peterssonValue L J₀ k f (Matrix.of B * g) = peterssonValue L J₀ k f B := by
  have hw := congrArg (fun z : ℂ => ‖z‖) (hf.wt J B h g hg)
  simp only [norm_mul, norm_pow] at hw
  unfold peterssonValue
  change ‖f (Matrix.of B * g)‖ ^ 2 * ‖((Matrix.of B * g)ᴴ * _ * (Matrix.of B * g)).det‖ ^ k = _
  rw [peterssonGram_det_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), mul_pow, ← hw]
  ring

/-- The real part identifies the +i eigenspace with the image of the real adjoint.
Consequently its complex dimension is half the real rank. -/
theorem finrank_frame_eigenspace (hJ : J ∈ hermitianDomain L J₀) :
    Module.finrank ℂ (Module.End.eigenspace ((adjointMatrix L ℝ J).map ofReal).mulVecLin I) =
      complexDimension L J₀ := by
  let A := adjointMatrix L ℝ J
  let E := Module.End.eigenspace (A.map ofReal).mulVecLin I
  let P := LinearMap.range A.mulVecLin
  have spec (x : Fin n → ℂ) : x ∈ E ↔
      A *ᵥ (fun i => (x i).re) = -(fun i => (x i).im) ∧
      A *ᵥ (fun i => (x i).im) = fun i => (x i).re := by
    change x ∈ Module.End.eigenspace _ I ↔ _
    rw [Module.End.mem_eigenspace_iff]
    constructor
    · intro h
      constructor <;> funext i
      · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Complex.re_sum,
          Complex.mul_re, Pi.smul_apply] using congrArg Complex.re (congrFun h i)
      · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Complex.im_sum,
          Complex.mul_im, Pi.smul_apply] using congrArg Complex.im (congrFun h i)
    · rintro ⟨hr, hi⟩
      funext i
      apply Complex.ext
      · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
          using congrFun hr i
      · simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
          using congrFun hi i
  let p : E →ₗ[ℝ] P := {
    toFun := fun x => ⟨fun i => (x.val i).re, ⟨fun i => (x.val i).im, ((spec x).mp x.2).2⟩⟩
    map_add' := by intro x y; ext i; rfl
    map_smul' := by intro c x; ext i; simp }
  have pinj : Function.Injective p := by
    intro x y he
    have hr : (fun i => (x.val i).re) = (fun i => (y.val i).re) := congrArg Subtype.val he
    have hi := (((spec x).mp x.2).1.symm.trans (congrArg A.mulVec hr)).trans ((spec y).mp y.2).1
    exact Subtype.ext (funext fun i => Complex.ext (congrFun hr i) (congrFun (neg_inj.mp hi) i))
  have psurj : Function.Surjective p := by
    rintro ⟨u, v, hv⟩
    have hc : A ^ 3 = -A := (show J ∈ periodPoints L from connectedComponentIn_subset _ _ hJ).1
    have hv' : A *ᵥ v = u := hv
    have hs : A *ᵥ (A *ᵥ u) = -u := by
      rw [← hv', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← pow_two, ← pow_succ, hc, Matrix.neg_mulVec]
    let z (i : Fin n) : ℂ := ⟨u i, -(A *ᵥ u) i⟩
    have hz : z ∈ E := (spec z).mpr ⟨by change A *ᵥ u = -(-(A *ᵥ u)); rw [neg_neg], by
      change A *ᵥ (-(A *ᵥ u)) = u
      rw [Matrix.mulVec_neg, hs, neg_neg]⟩
    exact ⟨⟨z,hz⟩, rfl⟩
  have hr := (LinearEquiv.ofBijective p ⟨pinj, psurj⟩).finrank_eq
  change Module.finrank ℝ E = A.rank at hr
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex] at hr
  change Module.finrank ℂ E = (adjointMatrix L ℝ J₀).rank / 2
  rw [← APZ.adjoint_rank_on_domain L J₀ J hJ, ← show 2 * Module.finrank ℂ E = (adjointMatrix L ℝ J).rank from hr]
  omega

/-- Columns of a basis of the +i eigenspace give a frame at every domain point. -/
theorem exists_frame_of_mem_hermitianDomain (hJ : J ∈ hermitianDomain L J₀) :
    ∃ B : FrameMatrix L J₀, IsFrame L J₀ J B := by
  let A := (adjointMatrix L ℝ J).map ofReal
  let E := Module.End.eigenspace A.mulVecLin I
  let b := Module.finBasisOfFinrankEq ℂ E (finrank_frame_eigenspace hJ)
  let M : FrameMatrix L J₀ := fun i j => (b j).val i
  refine ⟨M, hJ, ?_, ?_⟩
  · ext i j
    exact congrFun (Module.End.mem_eigenspace_iff.mp (b j).2) i
  · have hi : LinearIndependent ℂ (Matrix.of M).col :=
      b.linearIndependent.map' E.subtype (LinearMap.ker_eq_bot_of_injective E.subtype_injective)
    have hd := linearIndependent_iff_card_eq_finrank_span.mp hi
    simpa [Matrix.rank_eq_finrank_span_cols, Set.finrank] using hd.symm

private theorem frame_range (h : IsFrame L J₀ J B) :
    LinearMap.range (Matrix.of B).mulVecLin =
      Module.End.eigenspace ((adjointMatrix L ℝ J).map ofReal).mulVecLin I := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change _ *ᵥ (Matrix.of B *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, h.2.1, Matrix.smul_mulVec]
    rfl
  · rw [finrank_frame_eigenspace h.1]
    exact h.2.2.ge

/-- Any two frames above the same point are related by an invertible change of basis. -/
theorem IsFrame.exists_changeOfFrame (h : IsFrame L J₀ J B) {C : FrameMatrix L J₀}
    (hC : IsFrame L J₀ J C) : ∃ g : Matrix (Fin (complexDimension L J₀)) _ ℂ,
      g.det ≠ 0 ∧ Matrix.of B * g = Matrix.of C := by
  have hr := (frame_range h).trans (frame_range hC).symm
  have he i : ∃ v, Matrix.of B *ᵥ v = (Matrix.of C).col i := by
    change (Matrix.of C).col i ∈ LinearMap.range (Matrix.of B).mulVecLin
    rw [hr]
    exact ⟨Pi.single i 1, Matrix.mulVec_single_one (Matrix.of C) i⟩
  choose col hcol using he
  let g := Matrix.of fun i j => col j i
  have heq : Matrix.of B * g = Matrix.of C := by
    ext i j
    exact congrFun (hcol j) i
  refine ⟨g, ?_, heq⟩
  have hinj : Function.Injective g.mulVec := by
    intro x y hxy
    apply hC.mulVec_injective
    rw [← heq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  exact ((Matrix.isUnit_iff_isUnit_det g).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

theorem IsForm.peterssonValue_eq (hf : IsForm L J₀ Γ k f) (h : IsFrame L J₀ J B)
    {C : FrameMatrix L J₀} (hC : IsFrame L J₀ J C) :
    peterssonValue L J₀ k f B = peterssonValue L J₀ k f C := by
  obtain ⟨g,hg,he⟩ := h.exists_changeOfFrame hC
  change peterssonValue L J₀ k f B = peterssonValue L J₀ k f (Matrix.of C)
  simpa only [he] using (hf.peterssonValue_mul h g hg).symm

/-- Proposition 2.4(1), including descent to a real-valued function on the domain. -/
theorem IsForm.petersson_descends (hf : IsForm L J₀ Γ k f) :
    ∃ N : hermitianDomain L J₀ → ℝ, ∀ (x : hermitianDomain L J₀) (B : FrameMatrix L J₀),
      IsFrame L J₀ x B → ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).PosDef ∧
        peterssonValue L J₀ k f B = N x := by
  let frame (x : hermitianDomain L J₀) := (exists_frame_of_mem_hermitianDomain x.2).choose
  refine ⟨fun x => peterssonValue L J₀ k f (frame x), fun x B h => ?_⟩
  exact ⟨h.peterssonGram_posDef, hf.peterssonValue_eq h (exists_frame_of_mem_hermitianDomain x.2).choose_spec⟩

/-- The paper's positive determinant and the determinant norm in `IsForm.bdd` agree. -/
theorem IsFrame.norm_det_gram_eq_re (h : IsFrame L J₀ J B) :
    ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ =
      ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det.re :=
  (Complex.re_eq_norm.mpr h.peterssonGram_posDef.det_pos.le).symm

/-- A unique nonnegative bounded function realizes the Petersson value on every frame. -/
theorem IsForm.existsUnique_bounded_petersson (hf : IsForm L J₀ Γ k f) :
    ∃! N : hermitianDomain L J₀ → ℝ,
      (∀ (x : hermitianDomain L J₀) (B : FrameMatrix L J₀), IsFrame L J₀ x B →
        ‖f B‖ ^ 2 * ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det.re ^ k = N x) ∧
      ∃ C : ℝ, ∀ x, 0 ≤ N x ∧ N x ≤ C := by
  obtain ⟨N, hN⟩ := hf.petersson_descends
  obtain ⟨C, hC⟩ := hf.bdd
  have he (x : hermitianDomain L J₀) (B : FrameMatrix L J₀) (hB : IsFrame L J₀ x B) :
      ‖f B‖ ^ 2 * ((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det.re ^ k = N x := by
    rw [← hB.norm_det_gram_eq_re]
    exact (hN x B hB).2
  refine ⟨N, ⟨he, C, ?_⟩, ?_⟩
  · intro x
    obtain ⟨B, hB⟩ := exists_frame_of_mem_hermitianDomain x.2
    rw [← (hN x B hB).2]
    exact ⟨by unfold peterssonValue; positivity, hC x B hB⟩
  · rintro N' ⟨he', _⟩
    funext x
    obtain ⟨B, hB⟩ := exists_frame_of_mem_hermitianDomain x.2
    exact (he' x B hB).symm.trans (he x B hB)

end APZ.PureShimura
