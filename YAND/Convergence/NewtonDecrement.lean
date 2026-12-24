import YAND.Convergence.ScaledNewtonAsymptotics
import YAND.AffineGeometry.ScaledEnergy

open Set Filter Module InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_local_newton_decrement_bounds {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ x in 𝓝 z,
      A * ‖x - z‖ ^ 2 ≤ ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ ∧
      ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ ≤ D * ‖x - z‖ ^ 2 := by
  obtain ⟨r, m, M, B, hr, hm, hM0, hB0, hb⟩ := exists_local_hessian_bounds hf hpos
  refine ⟨m / 4, M ^ 2 / m, by positivity, by positivity, ?_⟩
  have hecont : ContinuousAt (fun x : E => ‖x - z‖) z := (continuous_id.sub continuous_const).norm.continuousAt
  have heN : ∀ᶠ x in 𝓝 z, (B / m) * ‖x - z‖ < 1 / 2 :=
    (hecont.const_mul (B / m)).eventually_lt_const (by norm_num)
  have hmem : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball z r := Metric.ball_mem_nhds z hr
  filter_upwards [hmem, heN] with x hx heN
  have hf' : ∀ y ∈ Metric.ball z r, ContDiffAt ℝ 3 f y := fun y hy => (hb y hy).1
  have hB : ∀ y ∈ Metric.ball z r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ B := fun y hy => (hb y hy).2.2.2
  have hco : ∀ u : E, m * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫_ℝ := by
    simpa only [hessianOperator_inner] using (hb x hx).2.1
  let Q := positiveOperatorEquiv (hessianOperator f x) (coercive_operator_strict _ hm hco)
  have hQ : Q.toContinuousLinearMap = hessianOperator f x := rfl
  have hn := newtonDirection_error_bound hf' hB hm hB0.le (convex_ball z r)
    (Metric.mem_ball_self hr) hx hg (hb x hx).2.1
  have hdn : ‖x - z‖ / 2 ≤ ‖newtonDirection f x‖ := by
    have hh : ‖x - z‖ ≤ ‖(x - z) + newtonDirection f x‖ + ‖newtonDirection f x‖ := by
      calc
        _ = ‖((x - z) + newtonDirection f x) - newtonDirection f x‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hmule := mul_le_mul_of_nonneg_right heN.le (norm_nonneg (x - z))
    nlinarith
  constructor
  · have hh := hco (newtonDirection f x)
    rw [newtonDirection_energy f x Q hQ] at hh
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ ‖x - z‖ / 2) (norm_nonneg _)).mpr hdn
    have hmuls := mul_le_mul_of_nonneg_left hs hm.le
    nlinarith
  · have hgrad := gradient_difference_le (fun y hy => (hf' y hy).of_le (by norm_num))
      (fun y hy => (hb y hy).2.2.1) (convex_ball z r) (Metric.mem_ball_self hr) hx
    rw [hg, sub_zero] at hgrad
    have ha := coercive_inverse_quadratic_bound Q hm hco (gradient f x)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hgrad
    have hi : (hessianOperator f x).inverse (gradient f x) = Q.symm (gradient f x) := by
      rw [← hQ, ContinuousLinearMap.inverse_equiv]
      rfl
    rw [hi]
    calc
      _ ≤ m⁻¹ * ‖gradient f x‖ ^ 2 := ha
      _ ≤ m⁻¹ * (M * ‖x - z‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hm.le)
      _ = _ := by ring

end YAND
