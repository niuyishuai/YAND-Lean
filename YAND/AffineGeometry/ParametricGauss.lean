import YAND.AffineGeometry.TransversalFrame
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.NormNum

namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {X : E → F} {x : E}

/-- Tangential projection of the actual derivative of the pushed-forward field. -/
noncomputable def inducedConnectionAt (t : AffineTransversal (fderiv ℝ X x))
    (V : E → E) : E →L[ℝ] E :=
  t.tangentProjection.comp (fderiv ℝ (fun y => fderiv ℝ X y (V y)) x)

/-- The actual second derivative, projected to the transversal coefficient. -/
noncomputable def fundamentalFormAt (t : AffineTransversal (fderiv ℝ X x)) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E F ℝ t.conormal).comp (fderiv ℝ (fderiv ℝ X) x)

theorem gauss_normal_coefficient (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {V : E → E} (hV : DifferentiableAt ℝ V x) (u : E) :
    t.conormal (fderiv ℝ (fun y => fderiv ℝ X y (V y)) x u) =
      fundamentalFormAt t u (V x) := by
  have hdX : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply hdX hV]
  simp [fundamentalFormAt]

theorem gauss_decomposition (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {V : E → E} (hV : DifferentiableAt ℝ V x) (u : E) :
    fderiv ℝ (fun y => fderiv ℝ X y (V y)) x u =
      fderiv ℝ X x (inducedConnectionAt t V u) + fundamentalFormAt t u (V x) • t.vector := by
  simpa only [inducedConnectionAt, ContinuousLinearMap.comp_apply,
    gauss_normal_coefficient t hX hV u] using
      (t.decomposition (fderiv ℝ (fun y => fderiv ℝ X y (V y)) x u)).symm

theorem fundamentalFormAt_symmetric (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) (u v : E) :
    fundamentalFormAt t u v = fundamentalFormAt t v u := by
  change t.conormal (fderiv ℝ (fderiv ℝ X) x u v) =
    t.conormal (fderiv ℝ (fderiv ℝ X) x v u)
  rw [(hX.isSymmSndFDerivAt (by simp)).eq u v]

theorem inducedConnectionAt_torsion_free (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {U V : E → E}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    inducedConnectionAt t V (U x) - inducedConnectionAt t U (V x) =
      VectorField.lieBracket ℝ U V x := by
  have h := congrArg t.tangentProjection
    (VectorField.fderiv_apply_lieBracket hX (by simp) hV hU)
  simpa [inducedConnectionAt] using h.symm

theorem inducedConnectionAt_add (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {V W : E → E}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    inducedConnectionAt t (V + W) = inducedConnectionAt t V + inducedConnectionAt t W := by
  have hdX : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have heq : (fun y => fderiv ℝ X y ((V + W) y)) =
      (fun y => fderiv ℝ X y (V y)) + (fun y => fderiv ℝ X y (W y)) := by
    funext y
    simp
  unfold inducedConnectionAt
  rw [heq, fderiv_add (hdX.clm_apply hV) (hdX.clm_apply hW)]
  ext u
  simp

theorem inducedConnectionAt_leibniz (t : AffineTransversal (fderiv ℝ X x))
    (hX : ContDiffAt ℝ 2 X x) {a : E → ℝ} {V : E → E}
    (ha : DifferentiableAt ℝ a x) (hV : DifferentiableAt ℝ V x) :
    inducedConnectionAt t (fun y => a y • V y) =
      a x • inducedConnectionAt t V + (fderiv ℝ a x).smulRight (V x) := by
  have hdX : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have heq : (fun y => fderiv ℝ X y (a y • V y)) =
      (fun y => a y • fderiv ℝ X y (V y)) := by
    funext y
    simp
  unfold inducedConnectionAt
  rw [heq, fderiv_fun_smul ha (hdX.clm_apply hV)]
  ext u
  simp

/-- Negative tangential derivative relative to the specified transversal frame. -/
noncomputable def shapeOperatorAt (t : AffineTransversal (fderiv ℝ X x))
    (ξ : E → F) : E →L[ℝ] E := -t.tangentProjection.comp (fderiv ℝ ξ x)

noncomputable def transversalConnectionAt (t : AffineTransversal (fderiv ℝ X x))
    (ξ : E → F) : E →L[ℝ] ℝ := t.conormal.comp (fderiv ℝ ξ x)

theorem weingarten_decomposition (t : AffineTransversal (fderiv ℝ X x))
    (ξ : E → F) (hξ : t.vector = ξ x) (u : E) :
    fderiv ℝ ξ x u = -fderiv ℝ X x (shapeOperatorAt t ξ u) +
      transversalConnectionAt t ξ u • ξ x := by
  simpa [shapeOperatorAt, transversalConnectionAt, hξ] using
    (t.decomposition (fderiv ℝ ξ x u)).symm

theorem hasFDerivAt_weingarten (t : AffineTransversal (fderiv ℝ X x))
    {ξ : E → F} (hξ : DifferentiableAt ℝ ξ x) (hv : t.vector = ξ x) :
    HasFDerivAt ξ (-(fderiv ℝ X x).comp (shapeOperatorAt t ξ) +
      (transversalConnectionAt t ξ).smulRight (ξ x)) x := by
  convert hξ.hasFDerivAt using 1
  ext u
  exact (weingarten_decomposition t ξ hv u).symm

end YAND
