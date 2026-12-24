import YAND.Analysis.ConvexHessian
import Mathlib.Analysis.Normed.Group.Bounded

open Set Module InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem strongConvex_sublevel_isCompact {f : E → ℝ} {mu : ℝ}
    (hf : ∀ x, ContDiffAt ℝ 1 f x) (hc : StrongConvexOn univ mu f) (hm : 0 < mu) (x0 : E) :
    IsCompact {x | f x ≤ f x0} := by
  have hgf : HasGradientFieldOn f (gradient f) univ := fun y _ =>
    gradient_hasFDerivAt ((hf y).differentiableAt (by norm_num))
  obtain ⟨z, hz, _⟩ := hgf.exists_unique_min hc hm
  let C := 2 * (f x0 - f z) / mu
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun y => (hf y).continuousAt)
  have hclosed : IsClosed {x | f x ≤ f x0} := isClosed_le hcont continuous_const
  apply (isCompact_closedBall z (C + 1)).of_isClosed_subset hclosed
  intro x hx
  have hh := hgf.strong_convex_gap hc (hgf.zero_at_min hz) x
  have hs : ‖x - z‖ ^ 2 ≤ C := by
    apply (le_div_iff₀ hm).mpr
    change f x ≤ f x0 at hx
    nlinarith
  have hn : ‖x - z‖ ≤ C + 1 := by nlinarith [sq_nonneg (‖x - z‖ - 1 / 2)]
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hn

theorem exists_sublevel_derivative_bounds {f : E → ℝ} {mu : ℝ}
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f) (hm : 0 < mu) (x0 : E) :
    ∃ G B : ℝ, 0 < G ∧ 0 < B ∧ ∀ x, f x ≤ f x0 →
      ‖gradient f x‖ ≤ G ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B := by
  have hcompact := strongConvex_sublevel_isCompact (fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)) hc hm x0
  have hcg : Continuous (gradient f) := continuous_iff_continuousAt.mpr (fun y =>
    (gradient_hasFDerivAt_hessian ((hf.contDiffAt (x := y)).of_le (by norm_num))).continuousAt)
  have hc3 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) y := hf.contDiffAt.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) y := h1.fderiv_right (by norm_num)
    have h3 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) y := h2.fderiv_right (by norm_num)
    exact h3.continuousAt
  obtain ⟨G, hG⟩ := hcompact.exists_bound_of_continuousOn hcg.continuousOn
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hc3.continuousOn
  refine ⟨|G| + 1, |B| + 1, by positivity, by positivity, ?_⟩
  intro x hx
  exact ⟨(hG x hx).trans ((le_abs_self G).trans (by linarith)),
    (hB x hx).trans ((le_abs_self B).trans (by linarith))⟩

end YAND
