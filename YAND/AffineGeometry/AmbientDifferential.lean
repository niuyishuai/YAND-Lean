import YAND.AffineGeometry.AmbientFrame
import YAND.AffineGeometry.ParametricPatch

namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem secondFDeriv_ambientAffine (A : F ≃L[ℝ] G) (b : G) (X : E → F) (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => A (X y) + b)) x u v =
      A (fderiv ℝ (fderiv ℝ X) x u v) := by
  have he : fderiv ℝ (fun y => A (X y) + b) =
      fun y => A.toContinuousLinearMap.comp (fderiv ℝ X y) :=
    funext fun y => fderiv_ambientAffine A b X y
  rw [he, fderiv_continuousLinearEquiv_comp]
  rfl

noncomputable def AffineTransversal.ambientAffine
    {X : E → F} {x : E} (t : AffineTransversal (fderiv ℝ X x)) (A : F ≃L[ℝ] G) (b : G) :
    AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x) where
  vector := A t.vector
  bijective := by
    rw [fderiv_ambientAffine]
    exact (t.mapLinearEquiv A).bijective

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  {X : E → F} {x : E}

theorem fundamentalFormAt_ambientAffine
    (t : AffineTransversal (fderiv ℝ X x)) (A : F ≃L[ℝ] G) (b : G)
    (s : AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x))
    (hs : s.vector = A t.vector) (u v : E) :
    fundamentalFormAt s u v = fundamentalFormAt t u v := by
  change s.conormal (fderiv ℝ (fderiv ℝ (fun y => A (X y) + b)) x u v) = _
  rw [secondFDeriv_ambientAffine]
  exact t.conormal_linearImage s A (fderiv_ambientAffine A b X x) hs _

theorem inducedConnectionAt_ambientAffine
    (t : AffineTransversal (fderiv ℝ X x)) (A : F ≃L[ℝ] G) (b : G)
    (s : AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x))
    (hs : s.vector = A t.vector) (V : E → E) (u : E) :
    inducedConnectionAt s V u = inducedConnectionAt t V u := by
  have he : (fun y => fderiv ℝ (fun z => A (X z) + b) y (V y)) =
      A ∘ (fun y => fderiv ℝ X y (V y)) := by
    funext y
    rw [fderiv_ambientAffine]
    rfl
  change s.tangentProjection (fderiv ℝ (fun y => fderiv ℝ (fun z => A (X z) + b) y (V y)) x u) = _
  rw [he, A.comp_fderiv]
  exact t.tangentProjection_linearImage s A (fderiv_ambientAffine A b X x) hs _

theorem transversalConnectionAt_ambientAffine
    (t : AffineTransversal (fderiv ℝ X x)) (A : F ≃L[ℝ] G) (b : G)
    (s : AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x))
    (hs : s.vector = A t.vector) (ξ : E → F) (u : E) :
    transversalConnectionAt s (A ∘ ξ) u = transversalConnectionAt t ξ u := by
  change s.conormal (fderiv ℝ (A ∘ ξ) x u) = _
  rw [A.comp_fderiv]
  exact t.conormal_linearImage s A (fderiv_ambientAffine A b X x) hs _

theorem shapeOperatorAt_ambientAffine
    (t : AffineTransversal (fderiv ℝ X x)) (A : F ≃L[ℝ] G) (b : G)
    (s : AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x))
    (hs : s.vector = A t.vector) (ξ : E → F) (u : E) :
    shapeOperatorAt s (A ∘ ξ) u = shapeOperatorAt t ξ u := by
  change -s.tangentProjection (fderiv ℝ (A ∘ ξ) x u) = -t.tangentProjection (fderiv ℝ ξ x u)
  rw [A.comp_fderiv]
  exact congrArg Neg.neg (t.tangentProjection_linearImage s A (fderiv_ambientAffine A b X x) hs _)

end YAND
