import YAND.Convergence.NewtonError
import YAND.Analysis.LocalHessianBounds
import Mathlib.Analysis.Asymptotics.Lemmas

open Set Filter Module InnerProductSpace Asymptotics
open scoped InnerProductSpace ContDiff Topology
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaledAffineDirection_exists_local_estimates {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    ∃ r C D : ℝ, 0 < r ∧ 0 < C ∧ 0 < D ∧
      ∀ x ∈ Metric.ball z r,
        ‖scaledAffineDirection f hdim x - newtonDirection f x‖ ≤ C * ‖x - z‖ ^ 2 ∧
        ‖(x - z) + scaledAffineDirection f hdim x‖ ≤ C * ‖x - z‖ ^ 2 ∧
        ‖scaledAffineDirection f hdim x‖ ≤ D * ‖x - z‖ := by
  obtain ⟨r, m, M, B, hr, hm, hM0, hB0, hb⟩ := exists_local_hessian_bounds hf hpos
  let C : ℝ := B / m + Fintype.card ι * B * M ^ 2 / ((Fintype.card ι + 2) * m ^ 3)
  have hC : 0 < C := by dsimp [C]; positivity
  have hf' : ∀ x ∈ Metric.ball z r, ContDiffAt ℝ 3 f x := fun x hx => (hb x hx).1
  have hM : ∀ x ∈ Metric.ball z r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := fun x hx => (hb x hx).2.2.1
  have hB : ∀ x ∈ Metric.ball z r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B := fun x hx => (hb x hx).2.2.2
  have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  refine ⟨min r 1, C, C + 1, lt_min hr (by norm_num), hC, by positivity, ?_⟩
  intro x hx
  have hxr : x ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hx
  have hH := (hb x hxr).2.1
  have he := scaledAffineDirection_local_error hdim hf' hM hB hm hB0.le (convex_ball z r) hz hxr hg hH
  have hd := scaledAffineDirection_distance_error hdim hf' hM hB hm hB0.le (convex_ball z r) hz hxr hg hH
  have he' : ‖(x - z) + scaledAffineDirection f hdim x‖ ≤ C * ‖x - z‖ ^ 2 := he
  have hn : ‖x - z‖ ≤ 1 := by
    have hh := (Metric.mem_ball.mp hx).le.trans (min_le_right r 1)
    simpa only [dist_eq_norm] using hh
  refine ⟨?_, he', ?_⟩
  · apply hd.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp [C]
    exact le_add_of_nonneg_left (div_nonneg hB0.le hm.le)
  · calc
      _ = ‖((x - z) + scaledAffineDirection f hdim x) - (x - z)‖ := by congr 1; abel
      _ ≤ ‖(x - z) + scaledAffineDirection f hdim x‖ + ‖x - z‖ := norm_sub_le _ _
      _ ≤ C * ‖x - z‖ ^ 2 + ‖x - z‖ := add_le_add_left he' _
      _ ≤ (C + 1) * ‖x - z‖ := by
        have hs : ‖x - z‖ ^ 2 ≤ ‖x - z‖ := by nlinarith [norm_nonneg (x - z)]
        nlinarith [mul_le_mul_of_nonneg_left hs hC.le]

theorem scaledAffineDirection_local_asymptotics {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    (fun x => scaledAffineDirection f hdim x - newtonDirection f x) =O[𝓝 z]
      (fun x => ‖x - z‖ ^ 2) ∧
    (fun x => (x - z) + scaledAffineDirection f hdim x) =O[𝓝 z]
      (fun x => ‖x - z‖ ^ 2) ∧
    (scaledAffineDirection f hdim) =O[𝓝 z] (fun x => ‖x - z‖) ∧
    ContinuousAt (scaledAffineDirection f hdim) z := by
  obtain ⟨r, C, D, hr, _, _, hb⟩ := scaledAffineDirection_exists_local_estimates hdim hf hg hpos
  have hmem : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball z r := Metric.ball_mem_nhds z hr
  have hd : (fun x => scaledAffineDirection f hdim x - newtonDirection f x) =O[𝓝 z]
      (fun x => ‖x - z‖ ^ 2) := IsBigO.of_bound C (hmem.mono fun x hx => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hb x hx).1)
  have he : (fun x => (x - z) + scaledAffineDirection f hdim x) =O[𝓝 z]
      (fun x => ‖x - z‖ ^ 2) := IsBigO.of_bound C (hmem.mono fun x hx => by
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hb x hx).2.1)
  have hp : (scaledAffineDirection f hdim) =O[𝓝 z] (fun x => ‖x - z‖) :=
    IsBigO.of_bound D (hmem.mono fun x hx => by simpa only [norm_norm] using (hb x hx).2.2)
  refine ⟨hd, he, hp, ?_⟩
  have he0 : Tendsto (fun x : E => ‖x - z‖) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun x : E => ‖x - z‖) := (continuous_id.sub continuous_const).norm
    simpa using hc.continuousAt.tendsto (x := z)
  simpa only [ContinuousAt, scaledAffineDirection_of_stationary f hdim z hg] using hp.trans_tendsto he0

/-- The stationary point is locally isolated; no normal is assigned at any stationary point. -/
theorem exists_local_gradient_ne {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    ∃ r > 0, ∀ x ∈ Metric.ball z r, x ≠ z → gradient f x ≠ 0 := by
  obtain ⟨r, m, M, B, hr, hm, _, hB0, hb⟩ := exists_local_hessian_bounds hf hpos
  let C := B / m
  have hC : 0 < C := div_pos hB0 hm
  refine ⟨min r (1 / (C + 1)), lt_min hr (by positivity), ?_⟩
  intro x hx hxz hgx
  have hxr : x ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) hx
  have he := newtonDirection_error_bound (fun y hy => (hb y hy).1)
    (fun y hy => (hb y hy).2.2.2) hm hB0.le (convex_ball z r)
    (Metric.mem_ball_self hr) hxr hg (hb x hxr).2.1
  have hn : newtonDirection f x = 0 := by simp [newtonDirection, hgx]
  rw [hn, add_zero] at he
  have he0 : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hxlt : ‖x - z‖ < 1 / (C + 1) := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
  have hc := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hxlt
  change ‖x - z‖ ≤ C * ‖x - z‖ ^ 2 at he
  nlinarith

end YAND
