import YAND.AffineGeometry.ParametricGauss

open Filter
open scoped Topology ContDiff
namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual second derivative under a nonlinear change of parameters. -/
theorem secondFDeriv_fun_comp {X : F → G} {φ : E → F} {x : E}
    (hX : ContDiffAt ℝ 2 X (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (u v : E) :
    fderiv ℝ (fderiv ℝ (X ∘ φ)) x u v =
      fderiv ℝ (fderiv ℝ X) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
        fderiv ℝ X (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) := by
  have hdφ := hφ.differentiableAt (by norm_num)
  have hDX : DifferentiableAt ℝ (fderiv ℝ X) (φ x) :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heX : ∀ᶠ y in 𝓝 (φ x), DifferentiableAt ℝ X y :=
    (hX.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have heφ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have he : fderiv ℝ (X ∘ φ) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ X (φ y)).comp (fderiv ℝ φ y)) := by
    filter_upwards [hdφ.continuousAt.eventually heX, heφ] with y hXy hφy
    exact fderiv_comp y hXy hφy
  have hd := (hDX.hasFDerivAt.comp x hdφ.hasFDerivAt).clm_comp hDφ.hasFDerivAt
  simp only [Function.comp_def] at hd
  rw [he.fderiv_eq, hd.fderiv]
  change fderiv ℝ X (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
    fderiv ℝ (fderiv ℝ X) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) = _
  exact add_comm _ _

end YAND
