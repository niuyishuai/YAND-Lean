import YAND.Convergence.LocalArmijo
import YAND.Convergence.NewtonDecrement

open Set Filter Module InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaledAffineDirection_eventually_unit_curvature {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x in 𝓝 z, |⟪gradient f (x + scaledAffineDirection f hdim x), scaledAffineDirection f hdim x⟫_ℝ| ≤
      c * |⟪gradient f x, scaledAffineDirection f hdim x⟫_ℝ| := by
  obtain ⟨r, m, M, B, hr, _, hM0, _, hb⟩ := exists_local_hessian_bounds hf hpos
  obtain ⟨r0, C, D, hr0, hC, hD, hp⟩ := scaledAffineDirection_exists_local_estimates hdim hf hg hpos
  obtain ⟨A, U, hA, _, hdec⟩ := exists_local_newton_decrement_bounds hf hg hpos
  let p := scaledAffineDirection f hdim
  have hcont : ContinuousAt p z := (scaledAffineDirection_local_asymptotics hdim hf hg hpos).2.2.2
  have hpz : p z = 0 := scaledAffineDirection_of_stationary f hdim z hg
  have ht : Tendsto (fun x => x + p x) (𝓝 z) (𝓝 z) := by
    convert! (continuousAt_id.add hcont).tendsto using 1
    simp [hpz]
  have hecont : ContinuousAt (fun x : E => ‖x - z‖) z := (continuous_id.sub continuous_const).norm.continuousAt
  have hsmall : ∀ᶠ x in 𝓝 z, (M * C * D) * ‖x - z‖ < c * A :=
    (hecont.const_mul (M * C * D)).eventually_lt_const (by simpa using mul_pos hc hA)
  have hmem0 : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball z r0 := Metric.ball_mem_nhds z hr0
  have hnext : ∀ᶠ x in 𝓝 z, x + p x ∈ Metric.ball z r := ht.eventually (Metric.ball_mem_nhds z hr)
  filter_upwards [hmem0, hnext, hsmall, hdec] with x hx hy hsmall ha
  have hgrad := gradient_difference_le (fun y hy => (hb y hy).1.of_le (by norm_num))
    (fun y hy => (hb y hy).2.2.1) (convex_ball z r) (Metric.mem_ball_self hr) hy
  rw [hg, sub_zero] at hgrad
  have heq : x + p x - z = (x - z) + p x := by abel
  rw [heq] at hgrad
  have hgrad' : ‖gradient f (x + p x)‖ ≤ M * (C * ‖x - z‖ ^ 2) :=
    hgrad.trans (mul_le_mul_of_nonneg_left (hp x hx).2.1 hM0.le)
  have ha0 : 0 ≤ ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ :=
    (mul_nonneg hA.le (sq_nonneg _)).trans ha.1
  change |⟪gradient f (x + p x), p x⟫_ℝ| ≤ _
  rw [scaledAffineDirection_slope, abs_neg, abs_of_nonneg ha0]
  calc
    _ ≤ ‖gradient f (x + p x)‖ * ‖p x‖ := abs_real_inner_le_norm _ _
    _ ≤ (M * (C * ‖x - z‖ ^ 2)) * (D * ‖x - z‖) :=
      mul_le_mul hgrad' (hp x hx).2.2 (norm_nonneg _) (by positivity)
    _ = ((M * C * D) * ‖x - z‖) * ‖x - z‖ ^ 2 := by ring
    _ ≤ (c * A) * ‖x - z‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)
    _ = c * (A * ‖x - z‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha.1 hc.le

theorem scaledAffineDirection_eventually_unit_strongWolfe {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hcHalf : c1 < 1 / 2) (hc12 : c1 < c2) (hc2 : c2 < 1) :
    ∀ᶠ x in 𝓝 z, StrongWolfe f (gradient f) x (scaledAffineDirection f hdim x) 1 c1 c2 := by
  filter_upwards [scaledAffineDirection_eventually_unit_armijo hdim hf hg hpos hc1 hcHalf,
    scaledAffineDirection_eventually_unit_curvature hdim hf hg hpos (hc1.trans hc12)] with x ha hc
  exact ⟨ha, hc12, hc2, by simpa only [one_smul] using hc⟩

end YAND
