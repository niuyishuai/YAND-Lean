import YAND.AffineGeometry.ParametricPatch

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Transport the actual direct-sum frame by an invertible ambient linear map. -/
def AffineTransversal.mapLinearEquiv {L : E →L[ℝ] F} (t : AffineTransversal L) (A : F ≃L[ℝ] G) :
    AffineTransversal (A.toContinuousLinearMap.comp L) where
  vector := A t.vector
  bijective := by
    have he : transversalMap (A.toContinuousLinearMap.comp L) (A t.vector) =
        A.toContinuousLinearMap.comp (transversalMap L t.vector) := by
      apply ContinuousLinearMap.ext
      intro q
      change A (L q.1) + q.2 • A t.vector = A (L q.1 + q.2 • t.vector)
      simp
    rw [he]
    exact A.bijective.comp t.bijective

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem AffineTransversal.conormal_linearImage
    {L : E →L[ℝ] F} {M : E →L[ℝ] G} (t : AffineTransversal L) (s : AffineTransversal M)
    (A : F ≃L[ℝ] G) (hM : M = A.toContinuousLinearMap.comp L)
    (hs : s.vector = A t.vector) (w : F) : s.conormal (A w) = t.conormal w := by
  have hm (v : E) : A (L v) = M v := by rw [hM]; rfl
  have he := congrArg s.conormal (congrArg A (t.decomposition w))
  simp only [map_add, map_smul, hm, ← hs, s.conormal_tangent, s.conormal_vector,
    smul_eq_mul, mul_one, zero_add] at he
  exact he.symm

theorem AffineTransversal.tangentProjection_linearImage
    {L : E →L[ℝ] F} {M : E →L[ℝ] G} (t : AffineTransversal L) (s : AffineTransversal M)
    (A : F ≃L[ℝ] G) (hM : M = A.toContinuousLinearMap.comp L)
    (hs : s.vector = A t.vector) (w : F) : s.tangentProjection (A w) = t.tangentProjection w := by
  have hm (v : E) : A (L v) = M v := by rw [hM]; rfl
  have he := congrArg s.tangentProjection (congrArg A (t.decomposition w))
  simp only [map_add, map_smul, hm, ← hs, s.tangentProjection_tangent,
    s.tangentProjection_vector, smul_zero, add_zero] at he
  exact he.symm

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] in
theorem fderiv_ambientAffine
    (A : F ≃L[ℝ] G) (b : G) (X : E → F) (x : E) :
    fderiv ℝ (fun y => A (X y) + b) x = A.toContinuousLinearMap.comp (fderiv ℝ X x) :=
  (fderiv_add_const b).trans A.comp_fderiv

end YAND

namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem transversalFrameMatrix_linearImage
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) :
    transversalFrameMatrix (A.toContinuousLinearMap.comp L) (A ξ) =
      LinearMap.toMatrix' A.toLinearMap * transversalFrameMatrix L ξ := by
  ext i j
  change transversalFrameMatrix (A.toContinuousLinearMap.comp L) (A ξ) i j =
    (LinearMap.toMatrix' A.toLinearMap *ᵥ (fun k => transversalFrameMatrix L ξ k j)) i
  rw [LinearMap.toMatrix'_mulVec]
  cases j with
  | inl j => rfl
  | inr j => rfl

theorem transversalFrameMatrix_det_linearImage
    (L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)) (ξ : (ι ⊕ Unit) → ℝ)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) :
    (transversalFrameMatrix (A.toContinuousLinearMap.comp L) (A ξ)).det =
      (LinearMap.toMatrix' A.toLinearMap).det * (transversalFrameMatrix L ξ).det := by
  rw [transversalFrameMatrix_linearImage, Matrix.det_mul]

end YAND
