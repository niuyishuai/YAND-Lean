import YAND.AffineGeometry.ParametricGauss
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open scoped Manifold ContDiff
namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem tangentSection_differentiableAt {V : E → E} {x : E}
    (hV : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) E)) x) :
    DifferentiableAt ℝ V x := by
  have h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) V x :=
    ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 1)).contMDiffAt.mdifferentiableAt
      (by simp)).comp x hV
  exact mdifferentiableAt_iff_differentiableAt.mp h

/-- The induced connection in parameter space, with Mathlib's section-first argument order. -/
noncomputable def inducedConnectionOn (X : E → F) (U : Set E)
    (t : ∀ x ∈ U, AffineTransversal (fderiv ℝ X x)) (V : E → E) (x : E) : E →L[ℝ] E := by
  classical
  exact if hx : x ∈ U then inducedConnectionAt (t x hx) V else fderiv ℝ V x

set_option backward.isDefEq.respectTransparency false in
theorem inducedConnection_isCovariantDerivativeOn (X : E → F)
    {U : Set E} (t : ∀ x ∈ U, AffineTransversal (fderiv ℝ X x))
    (hX : ∀ x ∈ U, ContDiffAt ℝ 2 X x) :
    IsCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace 𝓘(ℝ, E)) E
      (inducedConnectionOn X U t) U := by
  constructor
  · intro V W x hV hW hx
    simpa only [inducedConnectionOn, dite_eq_left hx] using
      inducedConnectionAt_add (t x hx) (hX x hx)
        (tangentSection_differentiableAt hV) (tangentSection_differentiableAt hW)
  · intro V a x hV ha hx
    have hdV := tangentSection_differentiableAt hV
    have hda : DifferentiableAt ℝ a x := mdifferentiableAt_iff_differentiableAt.mp ha
    simp only [inducedConnectionOn, dite_eq_left hx, mvfderiv_eq_fderiv]
    convert inducedConnectionAt_leibniz (t x hx) (hX x hx) hda hdV using 1

end YAND
