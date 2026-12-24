import YAND.Analysis.StrongSublevel
import YAND.AffineGeometry.AnalyticTangentBound

open Set Module InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_sublevel_tangent_bound {f : E → ℝ} {mu : ℝ} {L : NNReal}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiff ℝ 3 f) (hc : StrongConvexOn univ mu f) (hm : 0 < mu)
    (hL : LipschitzWith L (gradient f)) (x0 : E) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ x, f x ≤ f x0 → ∀ hg : gradient f x ≠ 0,
      ‖analyticAffineDirection f x (gradient f x) hdim hg + ‖gradient f x‖⁻¹ • gradient f x‖ ≤ T ∧
      ‖analyticAffineDirection f x (gradient f x) hdim hg‖ ^ 2 ≤ 1 + T ^ 2 := by
  obtain ⟨G, B, hG0, hB0, hb⟩ := exists_sublevel_derivative_bounds hf hc hm x0
  let T : ℝ := L / mu + Fintype.card ι * G * B / ((Fintype.card ι + 2) * mu ^ 2)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro x hx hg
  have hH : ∀ u : gradientTangentSpace (gradient f x),
      mu * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u.val u.val := by
    intro u
    exact strongConvex_hessian_lower (fun y => (hf.contDiffAt (x := y)).of_le (by norm_num)) hc x u.val
  have hM : ‖hessianOperator f x‖ ≤ (L : ℝ) := by
    rw [hessianOperator_norm]
    exact smooth_hessian_norm_le ((hf.contDiffAt (x := x)).of_le (by norm_num)) hL
  have ht := analyticAffineDirection_tangentBound hdim hg (hf.contDiffAt (x := x)) hm hH
    hM (hb x hx).2 (hb x hx).1
  refine ⟨ht, ?_⟩
  rw [analyticAffineDirection_norm_sq_decomposition f x (gradient f x) hdim hg]
  exact add_le_add_right ((sq_le_sq₀ (norm_nonneg _) hT).mpr ht) 1

end YAND
