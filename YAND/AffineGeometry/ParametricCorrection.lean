import YAND.AffineGeometry.ParametricVolume

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}

theorem parametricFundamentalMatrix_bilinear_apply
    (t : AffineTransversal (fderiv ℝ X x)) (u v : ι → ℝ) :
    fundamentalFormAt t u v = u ⬝ᵥ (parametricFundamentalMatrix t) *ᵥ v := by
  let B := (fundamentalFormAt t).toBilinForm
  have hm : LinearMap.BilinForm.toMatrix' B = parametricFundamentalMatrix t := by
    ext i j
    rfl
  rw [← hm, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  rfl

/-- The unique tangential correction against a covector for a nondegenerate Gauss form. -/
noncomputable def fundamentalCorrection (t : AffineTransversal (fderiv ℝ X x))
    (l : (ι → ℝ) →L[ℝ] ℝ) : ι → ℝ :=
  -((parametricFundamentalMatrix t)⁻¹ *ᵥ (fun i => l (Pi.single i 1)))

theorem fundamentalCorrection_equation (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (l : (ι → ℝ) →L[ℝ] ℝ) (u : ι → ℝ) :
    fundamentalFormAt t u (fundamentalCorrection t l) + l u = 0 := by
  rw [parametricFundamentalMatrix_bilinear_apply, fundamentalCorrection,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH,
    Matrix.one_mulVec, dotProduct_neg, ← coordinateCovector_apply]
  exact neg_add_cancel _

theorem fundamentalCorrection_unique (t : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (l : (ι → ℝ) →L[ℝ] ℝ) (Z : ι → ℝ)
    (hZ : ∀ u, fundamentalFormAt t u Z + l u = 0) :
    Z = fundamentalCorrection t l := by
  apply Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hH)
  ext i
  have h := hZ (Pi.single i 1)
  have hc := fundamentalCorrection_equation t hH l (Pi.single i 1)
  rw [parametricFundamentalMatrix_bilinear_apply] at h hc
  simp only [single_dotProduct, one_mul] at h hc
  linarith

end YAND
