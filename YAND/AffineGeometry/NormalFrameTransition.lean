import YAND.AffineGeometry.GradientTangent

open Module Matrix
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {b c : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}

/-- Coordinates of the same tangent vector in two frames with the same unit normal. -/
noncomputable def normalFrameTransition (hg : g ≠ 0)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) :
    (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  (normalTangentCoordinates hg hb).trans (normalTangentCoordinates hg hc).symm

omit [DecidableEq ι] in
theorem normalFrameTransition_tangent (hg : g ≠ 0)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) (u : ι → ℝ) :
    orthonormalCoordinateFrame b (u, 0) =
      orthonormalCoordinateFrame c (normalFrameTransition hg hb hc u, 0) := by
  have h := congrArg Subtype.val ((normalTangentCoordinates hg hc).apply_symm_apply
    (normalTangentCoordinates hg hb u))
  exact h.symm

omit [DecidableEq ι] in
theorem normalFrameTransition_frame (hg : g ≠ 0)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) (w : (ι → ℝ) × ℝ) :
    orthonormalCoordinateFrame b w =
      orthonormalCoordinateFrame c (normalFrameTransition hg hb hc w.1, w.2) := by
  have hd (d : OrthonormalBasis (ι ⊕ Unit) ℝ E) (v : (ι → ℝ) × ℝ) :
      orthonormalCoordinateFrame d v = orthonormalCoordinateFrame d (v.1, 0) + v.2 • d (Sum.inr ()) := by
    simp [orthonormalCoordinateFrame_apply]
  rw [hd b w, hd c, normalFrameTransition_tangent hg hb hc, hb, hc]

omit [DecidableEq ι] in
theorem normalFrameTransition_dotProduct (hg : g ≠ 0)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) (u v : ι → ℝ) :
    normalFrameTransition hg hb hc u ⬝ᵥ normalFrameTransition hg hb hc v = u ⬝ᵥ v := by
  have h := orthonormalCoordinateFrame_inner b (u, 0) (v, 0)
  rw [normalFrameTransition_tangent hg hb hc, normalFrameTransition_tangent hg hb hc,
    orthonormalCoordinateFrame_inner] at h
  simpa using h

theorem normalFrameTransition_matrix_orthogonal (hg : g ≠ 0)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) :
    (LinearMap.toMatrix' (normalFrameTransition hg hb hc).toLinearMap)ᵀ *
      LinearMap.toMatrix' (normalFrameTransition hg hb hc).toLinearMap = 1 := by
  let J := normalFrameTransition hg hb hc
  let B : LinearMap.BilinForm ℝ (ι → ℝ) := (1 : Matrix ι ι ℝ).toBilin'
  have hB : B.comp J.toLinearMap J.toLinearMap = B := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    simpa [B, Matrix.toBilin'_apply'] using normalFrameTransition_dotProduct hg hb hc u v
  have hm := congrArg LinearMap.BilinForm.toMatrix' hB
  simpa [B, LinearMap.BilinForm.toMatrix'_comp, J] using hm

theorem normalFrameTransition_abs_det (hg : g ≠ 0)
    (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (hc : c (Sum.inr ()) = ‖g‖⁻¹ • g) :
    |(LinearMap.toMatrix' (normalFrameTransition hg hb hc).toLinearMap).det| = 1 := by
  have hd := congrArg Matrix.det (normalFrameTransition_matrix_orthogonal hg hb hc)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hs : (LinearMap.toMatrix' (normalFrameTransition hg hb hc).toLinearMap).det ^ 2 = 1 := by
    nlinarith
  rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]

end YAND
