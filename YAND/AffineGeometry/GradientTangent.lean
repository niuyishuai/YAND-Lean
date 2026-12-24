import YAND.AffineGeometry.NormalCoordinateFunction
import YAND.AffineGeometry.ImplicitGraphCoordinates
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open Module Submodule Matrix
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangent space of a regular level set, expressed by its actual gradient. -/
noncomputable abbrev gradientTangentSpace (g : E) : Submodule ℝ E := (ℝ ∙ g)ᗮ

/-- The restriction of the actual ambient Hessian to the level-set tangent space. -/
noncomputable def gradientTangentHessian (f : E → ℝ) (z g : E) :
    LinearMap.BilinForm ℝ (gradientTangentSpace g) :=
  ((fderiv ℝ (fderiv ℝ f) z).bilinearComp
    (gradientTangentSpace g).subtypeL (gradientTangentSpace g).subtypeL).toBilinForm

/-- The tangential coordinates parametrise the entire orthogonal complement of g. -/
noncomputable def normalTangentCoordinates {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    (ι → ℝ) ≃L[ℝ] gradientTangentSpace g := by
  let L : (ι → ℝ) →ₗ[ℝ] E := (orthonormalCoordinateFrame b).toLinearMap.comp (LinearMap.inl ℝ (ι → ℝ) ℝ)
  have hmem (u : ι → ℝ) : L u ∈ gradientTangentSpace g := by
    rw [mem_orthogonal_singleton_iff_inner_right]
    exact (normalAligned_coordinate_tangent_iff hg hb (u, 0)).2 rfl
  let K := L.codRestrict (gradientTangentSpace g) hmem
  have hi : Function.Injective K := by
    intro u v huv
    have he : orthonormalCoordinateFrame b (u, 0) = orthonormalCoordinateFrame b (v, 0) :=
      congrArg Subtype.val huv
    exact congrArg Prod.fst ((orthonormalCoordinateFrame b).injective he)
  have hs : Function.Surjective K := by
    intro v
    let w := (orthonormalCoordinateFrame b).symm v.val
    have hw : w.2 = 0 := by
      apply (normalAligned_coordinate_tangent_iff hg hb w).1
      simpa [w] using (mem_orthogonal_singleton_iff_inner_right.mp v.property)
    refine ⟨w.1, Subtype.ext ?_⟩
    change orthonormalCoordinateFrame b (w.1, 0) = v.val
    rw [← hw]
    exact (orthonormalCoordinateFrame b).apply_symm_apply v.val
  exact (LinearEquiv.ofBijective K ⟨hi, hs⟩).toContinuousLinearEquiv

theorem normalTangentCoordinates_apply {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (u : ι → ℝ) :
    (normalTangentCoordinates hg hb u).val = orthonormalCoordinateFrame b (u, 0) := rfl

variable [DecidableEq ι]

theorem normalCoordinateFunction_tangent_nondegenerate
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {f : E → ℝ} {z g : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    (gradientTangentHessian f z g).Nondegenerate ↔
      IsUnit (levelTangentHessian (normalCoordinateFunction b f z) 0).det := by
  let e := normalTangentCoordinates hg hb
  let bt := (Pi.basisFun ℝ ι).map e.toLinearEquiv
  have hm : LinearMap.BilinForm.toMatrix bt (gradientTangentHessian f z g) =
      levelTangentHessian (normalCoordinateFunction b f z) 0 := by
    ext i j
    change fderiv ℝ (fderiv ℝ f) z (orthonormalCoordinateFrame b (Pi.single i 1, 0))
      (orthonormalCoordinateFrame b (Pi.single j 1, 0)) = _
    exact (normalCoordinateFunction_secondFDeriv hf (Pi.single i 1, 0) (Pi.single j 1, 0)).symm
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bt, hm, isUnit_iff_ne_zero]

end YAND
