import YAND.AffineGeometry.PointwiseAmbient
import YAND.AffineGeometry.ReparametrizationField
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuousLinearEquiv_matrix_det_ne_zero (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    (LinearMap.toMatrix' J.toLinearMap).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply LinearMap.isUnit_toMatrix'_iff.mpr
  exact (Module.End.isUnit_iff _).mpr J.bijective

theorem parametricScaleField_reparametrize
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x))) (ht : t.vector = ξ (φ x)) :
    parametricScaleField (X ∘ φ) (ξ ∘ φ) x = parametricScaleField X ξ (φ x) := by
  have hXd := hX.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  let s := t.pullbackParametrization hXd hφd J hJ
  have hs : s.vector = (ξ ∘ φ) x := ht
  have hf : (transversalFrameMatrix (fderiv ℝ (X ∘ φ) x) ((ξ ∘ φ) x)).det =
      (LinearMap.toMatrix' J.toLinearMap).det *
        (transversalFrameMatrix (fderiv ℝ X (φ x)) (ξ (φ x))).det := by
    rw [fderiv_comp x hXd hφd, hJ]
    exact transversalFrameMatrix_det_reparametrize _ _ _
  unfold parametricScaleField affineTransversalScale
  rw [parametricFundamentalField_eq s hs, parametricFundamentalField_eq t ht,
    parametricFundamentalMatrix_det_reparametrize hX hφ J hJ t s rfl,
    hf, abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 (continuousLinearEquiv_matrix_det_ne_zero J))]

omit [DecidableEq ι] in
/-- The pointwise derivative is invertible on a neighborhood, derived from C² regularity. -/
theorem eventually_fderiv_isInvertible
    {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ φ y).IsInvertible := by
  have hi : (fderiv ℝ φ x).IsInvertible := ⟨J, hJ.symm⟩
  have hd : ContDiffAt ℝ 0 (fderiv ℝ φ) x := hφ.fderiv_right (by norm_num)
  exact hd.continuousAt.eventually hi.eventually_nhds

theorem parametricScaleField_reparametrize_germ
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X (φ x)) (hξ : ContDiffAt ℝ 1 ξ (φ x))
    (hφ : ContDiffAt ℝ 3 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X (φ x)) (ξ (φ x))).det) :
    parametricScaleField (X ∘ φ) (ξ ∘ φ) =ᶠ[𝓝 x] parametricScaleField X ξ ∘ φ := by
  have hXnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 X (φ y) :=
    hφ.continuousAt.eventually ((hX.of_le (by norm_num) : ContDiffAt ℝ 2 X (φ x)).eventually (by norm_num))
  have hφnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y :=
    (hφ.of_le (by norm_num) : ContDiffAt ℝ 2 φ x).eventually (by norm_num)
  have htnear := hφ.continuousAt.eventually (eventually_frameDet_isUnit (hX.of_le (by norm_num))
    (hξ.of_le (by norm_num)) ht)
  filter_upwards [hXnear, hφnear, htnear,
    eventually_fderiv_isInvertible (hφ.of_le (by norm_num)) J hJ] with y hXy hφy hty hJy
  obtain ⟨K, hK⟩ := hJy
  exact parametricScaleField_reparametrize hXy hφy K hK.symm
    (AffineTransversal.ofFrameDet _ _ hty) rfl

theorem parametricScaleField_fderiv_reparametrize
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X (φ x)) (hξ : ContDiffAt ℝ 1 ξ (φ x))
    (hφ : ContDiffAt ℝ 3 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X (φ x)) (ξ (φ x))).det)
    (hH : IsUnit (parametricFundamentalField X ξ (φ x)).det) :
    fderiv ℝ (parametricScaleField (X ∘ φ) (ξ ∘ φ)) x =
      (fderiv ℝ (parametricScaleField X ξ) (φ x)).comp J.toContinuousLinearMap := by
  rw [(parametricScaleField_reparametrize_germ hX hξ hφ J hJ ht).fderiv_eq]
  rw [fderiv_comp x ((parametricScaleField_contDiffAt 1 hX hξ ht hH).differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)), hJ]

theorem parametricCorrectionField_reparametrize
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X (φ x)) (hξ : ContDiffAt ℝ 1 ξ (φ x))
    (hφ : ContDiffAt ℝ 3 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x))) (ht : t.vector = ξ (φ x))
    (hH : IsUnit (parametricFundamentalField X ξ (φ x)).det) :
    J (parametricCorrectionField (X ∘ φ) (ξ ∘ φ) x) = parametricCorrectionField X ξ (φ x) := by
  have hX2 : ContDiffAt ℝ 2 X (φ x) := hX.of_le (by norm_num)
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.of_le (by norm_num)
  have hXd := hX.differentiableAt (by norm_num)
  have hφd := hφ.differentiableAt (by norm_num)
  have hξd := hξ.differentiableAt (by norm_num)
  let s := t.pullbackParametrization hXd hφd J hJ
  have hs : s.vector = (ξ ∘ φ) x := ht
  have htH : IsUnit (parametricFundamentalMatrix t).det := by
    rwa [parametricFundamentalField_eq t ht] at hH
  have hsH : IsUnit (parametricFundamentalMatrix s).det := by
    rw [parametricFundamentalMatrix_det_reparametrize hX2 hφ2 J hJ t s rfl]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero 2 (continuousLinearEquiv_matrix_det_ne_zero J)) htH.ne_zero)
  have htF : IsUnit (transversalFrameMatrix (fderiv ℝ X (φ x)) (ξ (φ x))).det := by
    rw [← ht]; exact transversalFrameMatrix_det_isUnit _ t
  rw [parametricCorrectionField_eq t ht]
  apply fundamentalCorrection_unique t htH
  intro u
  have hh := parametricCorrectionField_equation s hs hsH (J.symm u)
  rw [parametricScaleField_reparametrize hX2 hφ2 J hJ t ht,
    transversalConnectionAt_reparametrize hXd hφd hξd J hJ t s rfl,
    parametricScaleField_fderiv_reparametrize hX hξ hφ J hJ htF hH,
    fundamentalFormAt_reparametrize hX2 hφ2 J hJ t s rfl] at hh
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at hh
  have hJu : J.toContinuousLinearMap (J.symm u) = u := J.apply_symm_apply u
  rw [hJu] at hh
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  linarith

/-- C³ point values are independent of an arbitrary locally invertible C³ parametrization. -/
theorem parametricAffineNormal_reparametrize
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X (φ x)) (hξ : ContDiffAt ℝ 1 ξ (φ x))
    (hφ : ContDiffAt ℝ 3 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x))) (ht : t.vector = ξ (φ x))
    (hH : IsUnit (parametricFundamentalField X ξ (φ x)).det) :
    parametricAffineNormal (X ∘ φ) (ξ ∘ φ) x = parametricAffineNormal X ξ (φ x) := by
  unfold parametricAffineNormal
  rw [parametricScaleField_reparametrize (hX.of_le (by norm_num)) (hφ.of_le (by norm_num)) J hJ t ht,
    fderiv_comp x (hX.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num)), hJ]
  change _ + fderiv ℝ X (φ x) (J (parametricCorrectionField (X ∘ φ) (ξ ∘ φ) x)) = _
  rw [parametricCorrectionField_reparametrize hX hξ hφ J hJ t ht hH]
  rfl

end YAND
