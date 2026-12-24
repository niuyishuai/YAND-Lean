import YAND.AffineGeometry.ImplicitHessianTrace
import YAND.AffineGeometry.ImplicitGraphCoordinates
import YAND.AffineGeometry.GraphNormal

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : (ι → ℝ) × ℝ → ℝ} {ψ : (ι → ℝ) → ℝ} {z : (ι → ℝ) × ℝ} {q : ℝ}

/-- The normal-aligned analytical representative of (2.1), with last component -1. -/
noncomputable def levelAffineDirection (f : (ι → ℝ) × ℝ → ℝ) (z : (ι → ℝ) × ℝ)
    (q : ℝ) : (ι → ℝ) × ℝ :=
  ((levelTangentHessian f z)⁻¹ *ᵥ
    (levelMixedHessian f z - (q / (Fintype.card ι + 2)) •
      fun k => trace ((levelTangentHessian f z)⁻¹ * levelTangentThird f z k)), -1)

theorem normalAligned_coordinateHessian_isUnit
    (hf : ContDiffAt ℝ 2 f z) (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z)
    (hH : IsUnit (levelTangentHessian f z).det) : IsUnit (coordinateHessian ψ z.1).det := by
  rw [normalAligned_coordinateHessian hf hψ hz hq hD hDψ he]
  exact Matrix.isUnit_det_of_left_inverse (negInv_smul_matrix_left_inverse hH hq)

theorem normalAligned_graphScaleDifferential
    (hf : ContDiffAt ℝ 3 f z) (hψ : ContDiffAt ℝ 3 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z)
    (hH : IsUnit (levelTangentHessian f z).det) (k : ι) :
    graphScaleDifferential ψ z.1 k = affineGraphScale (coordinateHessian ψ z.1) /
      (Fintype.card ι + 2) * (trace ((levelTangentHessian f z)⁻¹ * levelTangentThird f z k) -
        (Fintype.card ι + 2) * levelMixedHessian f z k / q) := by
  have hA := normalAligned_coordinateHessian_isUnit (hf.of_le (by norm_num))
    (hψ.of_le (by norm_num)) hz hq hD hDψ he hH
  unfold graphScaleDifferential
  rw [fderiv_affineGraphScale_comp_apply
    ((coordinateHessian_contDiffAt hψ).differentiableAt (by norm_num)) hA,
    normalAligned_coordinateHessian_fderiv hf hψ hz hq hD hDψ he,
    normalAligned_coordinateHessian (hf.of_le (by norm_num)) (hψ.of_le (by norm_num))
      hz hq hD hDψ he,
    trace_implicitHessian_third hH hq (levelTangentHessian_symmetric (hf.of_le (by norm_num)))]

/-- Formula (2.1) in normal-aligned coordinates, obtained from the actual C³ graph normal. -/
theorem normalAligned_graphAffineNormal
    (hf : ContDiffAt ℝ 3 f z) (hψ : ContDiffAt ℝ 3 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : q ≠ 0)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z)
    (hH : IsUnit (levelTangentHessian f z).det) :
    (- (affineGraphScale (coordinateHessian ψ z.1))⁻¹) • graphAffineNormal ψ z.1 =
      ((levelTangentHessian f z)⁻¹ *ᵥ
        (levelMixedHessian f z - (q / (Fintype.card ι + 2)) •
          fun k => trace ((levelTangentHessian f z)⁻¹ * levelTangentThird f z k)), -1) := by
  have hA := normalAligned_coordinateHessian_isUnit (hf.of_le (by norm_num))
    (hψ.of_le (by norm_num)) hz hq hD hDψ he hH
  have ha := (affineGraphScale_pos hA).ne'
  have hn : (Fintype.card ι : ℝ) + 2 ≠ 0 := by positivity
  have hi : (coordinateHessian ψ z.1)⁻¹ = (-q) • (levelTangentHessian f z)⁻¹ := by
    rw [normalAligned_coordinateHessian (hf.of_le (by norm_num)) (hψ.of_le (by norm_num))
      hz hq hD hDψ he]
    exact Matrix.inv_eq_left_inv (negInv_smul_matrix_left_inverse hH hq)
  apply Prod.ext
  · change (- (affineGraphScale (coordinateHessian ψ z.1))⁻¹) •
      (-((coordinateHessian ψ z.1)⁻¹ *ᵥ graphScaleDifferential ψ z.1)) = _
    have hscalar (a b : ℝ) (v : ι → ℝ) : (-a) • (-((-b) • v)) = (-a * b) • v := by
      ext i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [hi, Matrix.smul_mulVec, hscalar, ← Matrix.mulVec_smul]
    congr 1
    ext k
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [normalAligned_graphScaleDifferential hf hψ hz hq hD hDψ he hH]
    field_simp
    ring
  · change (- (affineGraphScale (coordinateHessian ψ z.1))⁻¹) *
      (affineGraphScale (coordinateHessian ψ z.1) + fderiv ℝ ψ z.1 _) = -1
    simp [hDψ, ha]

/-- The positive magnitude in the paper, with q>0 and no definiteness assumption on H. -/
theorem normalAligned_graphScale
    (hf : ContDiffAt ℝ 2 f z) (hψ : ContDiffAt ℝ 2 ψ z.1)
    (hz : ψ z.1 = z.2) (hq : 0 < q)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hDψ : fderiv ℝ ψ z.1 = 0) (he : ∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) :
    affineGraphScale (coordinateHessian ψ z.1) =
      (|(levelTangentHessian f z).det| / q ^ Fintype.card ι) ^
        (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) := by
  rw [normalAligned_coordinateHessian hf hψ hz hq.ne' hD hDψ he]
  unfold affineGraphScale
  rw [Matrix.det_smul, abs_mul, abs_pow, abs_neg, abs_inv, abs_of_pos hq]
  simp only [inv_pow, div_eq_mul_inv, mul_comm]

/-- The analytical vector comes from an actual local level-set graph, rather than an assumed graph. -/
theorem exists_normalAligned_graphAffineNormal
    (hf : ContDiffAt ℝ 3 f z) (hq : 0 < q)
    (hD : fderiv ℝ f z = q • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
    (hH : IsUnit (levelTangentHessian f z).det) :
    ∃ ψ : (ι → ℝ) → ℝ, ψ z.1 = z.2 ∧ ContDiffAt ℝ 3 ψ z.1 ∧
      fderiv ℝ ψ z.1 = 0 ∧
      (∀ᶠ x in 𝓝 z.1, f (x, ψ x) = f z) ∧
      (∀ᶠ y in 𝓝 z, f y = f z ↔ ψ y.1 = y.2) ∧
      IsUnit (coordinateHessian ψ z.1).det ∧
      (- (affineGraphScale (coordinateHessian ψ z.1))⁻¹) • graphAffineNormal ψ z.1 =
        levelAffineDirection f z q ∧
      affineGraphScale (coordinateHessian ψ z.1) =
        (|(levelTangentHessian f z).det| / q ^ Fintype.card ι) ^
          (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨ψ, hz, hψ, hDψ, he, hiff⟩ := exists_normalAligned_implicitGraph hf (by norm_num) hq.ne' hD
  refine ⟨ψ, hz, hψ, hDψ, he, hiff, ?_, ?_, ?_⟩
  · exact normalAligned_coordinateHessian_isUnit (hf.of_le (by norm_num))
      (hψ.of_le (by norm_num)) hz hq.ne' hD hDψ he hH
  · exact normalAligned_graphAffineNormal hf hψ hz hq.ne' hD hDψ he hH
  · exact normalAligned_graphScale (hf.of_le (by norm_num)) (hψ.of_le (by norm_num))
      hz hq hD hDψ he

end YAND
