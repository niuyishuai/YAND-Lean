import YAND.AffineGeometry.ParametricVolume

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Reparametrize the tangent frame while keeping the ambient transversal vector. -/
def AffineTransversal.reparametrize {L : F →L[ℝ] G} (t : AffineTransversal L) (J : E ≃L[ℝ] F) :
    AffineTransversal (L.comp J.toContinuousLinearMap) where
  vector := t.vector
  bijective := by
    have he : transversalMap (L.comp J.toContinuousLinearMap) t.vector =
        (transversalMap L t.vector).comp (J.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro q
      rfl
    rw [he]
    exact t.bijective.comp (J.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).bijective

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem AffineTransversal.conormal_reparametrize
    {L : F →L[ℝ] G} {M : E →L[ℝ] G} (t : AffineTransversal L) (s : AffineTransversal M)
    (J : E ≃L[ℝ] F) (hM : M = L.comp J.toContinuousLinearMap)
    (hs : s.vector = t.vector) (w : G) : s.conormal w = t.conormal w := by
  have hm (v : F) : L v = M (J.symm v) := by rw [hM]; simp
  have he := congrArg s.conormal (t.decomposition w)
  simp only [map_add, map_smul, hm, ← hs, s.conormal_tangent, s.conormal_vector,
    smul_eq_mul, mul_one, zero_add] at he
  exact he.symm

theorem AffineTransversal.tangentProjection_reparametrize
    {L : F →L[ℝ] G} {M : E →L[ℝ] G} (t : AffineTransversal L) (s : AffineTransversal M)
    (J : E ≃L[ℝ] F) (hM : M = L.comp J.toContinuousLinearMap)
    (hs : s.vector = t.vector) (w : G) : s.tangentProjection w = J.symm (t.tangentProjection w) := by
  have hm (v : F) : L v = M (J.symm v) := by rw [hM]; simp
  have he := congrArg s.tangentProjection (t.decomposition w)
  simp only [map_add, map_smul, hm, ← hs, s.tangentProjection_tangent,
    s.tangentProjection_vector, smul_zero, add_zero] at he
  exact he.symm

end YAND

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem transversalFrameMatrix_reparametrize
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    transversalFrameMatrix (L.comp J.toContinuousLinearMap) ξ =
      transversalFrameMatrix L ξ * Matrix.fromBlocks (LinearMap.toMatrix' J.toLinearMap) 0 0 1 := by
  ext i j
  change transversalFrameMatrix (L.comp J.toContinuousLinearMap) ξ i j =
    (transversalFrameMatrix L ξ *ᵥ (fun k =>
      Matrix.fromBlocks (LinearMap.toMatrix' J.toLinearMap) 0 0 (1 : Matrix Unit Unit ℝ) k j)) i
  rw [transversalFrameMatrix_mulVec]
  cases j with
  | inl j =>
    simp [transversalFrameMatrix, LinearMap.toMatrix'_apply]
  | inr j =>
    cases j
    simp [transversalFrameMatrix]
    change L 0 i = 0
    simp

theorem transversalFrameMatrix_det_reparametrize
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    (transversalFrameMatrix (L.comp J.toContinuousLinearMap) ξ).det =
      (LinearMap.toMatrix' J.toLinearMap).det * (transversalFrameMatrix L ξ).det := by
  rw [transversalFrameMatrix_reparametrize, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, mul_comm]

end YAND
