import YAND.AffineGeometry.GraphFrame
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_graphTangent_field {p : E → E →L[ℝ] ℝ} {x : E}
    (hp : DifferentiableAt ℝ p x) (v u : E) :
    fderiv ℝ (fun y => graphTangent (p y) v) x u = (0, fderiv ℝ p x u v) := by
  change fderiv ℝ (fun y => (v, p y v)) x u = _
  rw [DifferentiableAt.fderiv_prodMk (differentiableAt_const v)
    (hp.clm_apply (differentiableAt_const v)), fderiv_clm_apply hp (differentiableAt_const v)]
  simp

/-- The constant-coordinate Gauss formula for a genuine graph, with no orthogonality assumption. -/
theorem graph_gauss_coordinates {ψ : E → ℝ} {x : E} (hψ : ContDiffAt ℝ 2 ψ x)
    {ξ : E × ℝ} (hξ : graphConormal (fderiv ℝ ψ x) ξ ≠ 0) (u v : E) :
    fderiv ℝ (fun y => graphTangent (fderiv ℝ ψ y) v) x u =
      graphTangent (fderiv ℝ ψ x)
        (-((fderiv ℝ (fderiv ℝ ψ) x u v) / graphConormal (fderiv ℝ ψ x) ξ) • ξ.1) +
      ((fderiv ℝ (fderiv ℝ ψ) x u v) / graphConormal (fderiv ℝ ψ x) ξ) • ξ := by
  have hp : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_graphTangent_field hp]
  simpa using (graph_transversal_decomposition (fderiv ℝ ψ x) hξ
    (0, fderiv ℝ (fderiv ℝ ψ) x u v)).symm

/-- Normal component of the derivative of a compatible transversal written in graph coordinates. -/
theorem graphConormal_fderiv_transversal
    {p : E → E →L[ℝ] ℝ} {a : E → ℝ} {Z : E → E} {x : E}
    (hp : DifferentiableAt ℝ p x) (ha : DifferentiableAt ℝ a x)
    (hZ : DifferentiableAt ℝ Z x) (u : E) :
    graphConormal (p x) (fderiv ℝ (fun y => (Z y, a y + p y (Z y))) x u) =
      fderiv ℝ a x u + fderiv ℝ p x u (Z x) := by
  have hd : HasFDerivAt (fun y => (Z y, a y + p y (Z y)))
      ((fderiv ℝ Z x).prod (fderiv ℝ a x +
        ((p x).comp (fderiv ℝ Z x) + (fderiv ℝ p x).flip (Z x)))) x :=
    hZ.hasFDerivAt.prodMk (ha.hasFDerivAt.add (hp.hasFDerivAt.clm_apply hZ.hasFDerivAt))
  rw [hd.fderiv]
  simp only [graphConormal_apply, ContinuousLinearMap.prod_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

end YAND
