import YAND.AffineGeometry.SecondDerivativeChain
import YAND.AffineGeometry.ReparametrizationFrame
import YAND.AffineGeometry.ParametricVolume

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem fundamentalFormAt_reparametrize
    {X : F → G} {φ : E → F} {x : E}
    (hX : ContDiffAt ℝ 2 X (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (J : E ≃L[ℝ] F) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x)))
    (s : AffineTransversal (fderiv ℝ (X ∘ φ) x)) (hs : s.vector = t.vector) (u v : E) :
    fundamentalFormAt s u v = fundamentalFormAt t (J u) (J v) := by
  have hM : fderiv ℝ (X ∘ φ) x = (fderiv ℝ X (φ x)).comp J.toContinuousLinearMap := by
    rw [fderiv_comp x (hX.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num)), hJ]
  change s.conormal (fderiv ℝ (fderiv ℝ (X ∘ φ)) x u v) = _
  rw [t.conormal_reparametrize s J hM hs, secondFDeriv_fun_comp hX hφ,
    map_add, t.conormal_tangent, add_zero, hJ]
  rfl

theorem transversalConnectionAt_reparametrize
    {X : F → G} {φ : E → F} {ξ : F → G} {x : E}
    (hX : DifferentiableAt ℝ X (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (hξ : DifferentiableAt ℝ ξ (φ x))
    (J : E ≃L[ℝ] F) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x)))
    (s : AffineTransversal (fderiv ℝ (X ∘ φ) x)) (hs : s.vector = t.vector) (u : E) :
    transversalConnectionAt s (ξ ∘ φ) u = transversalConnectionAt t ξ (J u) := by
  have hM : fderiv ℝ (X ∘ φ) x = (fderiv ℝ X (φ x)).comp J.toContinuousLinearMap := by
    rw [fderiv_comp x hX hφ, hJ]
  change s.conormal (fderiv ℝ (ξ ∘ φ) x u) = _
  rw [t.conormal_reparametrize s J hM hs, fderiv_comp x hξ hφ, hJ]
  rfl

end YAND

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem parametricFundamentalMatrix_reparametrize
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x)))
    (s : AffineTransversal (fderiv ℝ (X ∘ φ) x)) (hs : s.vector = t.vector) :
    parametricFundamentalMatrix s = (LinearMap.toMatrix' J.toLinearMap)ᵀ *
      parametricFundamentalMatrix t * LinearMap.toMatrix' J.toLinearMap := by
  let B := (fundamentalFormAt t).toBilinForm
  have he : (fundamentalFormAt s).toBilinForm = B.comp J.toLinearMap J.toLinearMap := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    exact fundamentalFormAt_reparametrize hX hφ J hJ t s hs u v
  change LinearMap.BilinForm.toMatrix' ((fundamentalFormAt s).toBilinForm) =
    (LinearMap.toMatrix' J.toLinearMap)ᵀ * LinearMap.BilinForm.toMatrix' B * LinearMap.toMatrix' J.toLinearMap
  rw [he, LinearMap.BilinForm.toMatrix'_comp]

theorem parametricFundamentalMatrix_det_reparametrize
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x)))
    (s : AffineTransversal (fderiv ℝ (X ∘ φ) x)) (hs : s.vector = t.vector) :
    (parametricFundamentalMatrix s).det =
      (LinearMap.toMatrix' J.toLinearMap).det ^ 2 * (parametricFundamentalMatrix t).det := by
  rw [parametricFundamentalMatrix_reparametrize hX hφ J hJ t s hs,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem parametricMetricVolume_reparametrize
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {φ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hJ : fderiv ℝ φ x = J.toContinuousLinearMap)
    (t : AffineTransversal (fderiv ℝ X (φ x)))
    (s : AffineTransversal (fderiv ℝ (X ∘ φ) x)) (hs : s.vector = t.vector) :
    Real.sqrt |(parametricFundamentalMatrix s).det| =
      |(LinearMap.toMatrix' J.toLinearMap).det| * Real.sqrt |(parametricFundamentalMatrix t).det| := by
  rw [parametricFundamentalMatrix_det_reparametrize hX hφ J hJ t s hs, abs_mul,
    abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end YAND
