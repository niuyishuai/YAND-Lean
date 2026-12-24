import YAND.Analysis.ObjectiveTaylor
import YAND.AffineGeometry.ScaledEnergy
import YAND.Convergence.ScaledNewtonAsymptotics
import YAND.Core.LineSearch

open Set Filter Module InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaledAffineDirection_eventually_unit_decrease {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u)
    {sigma : ℝ} (hsigma : sigma < 1 / 2) :
    ∀ᶠ x in 𝓝 z, f (x + scaledAffineDirection f hdim x) ≤ f x - sigma *
      ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ := by
  obtain ⟨r, m, M, B, hr, hm, hM0, hB0, hb⟩ := exists_local_hessian_bounds hf hpos
  obtain ⟨r0, C, D, hr0, hC, hD, hp⟩ := scaledAffineDirection_exists_local_estimates hdim hf hg hpos
  let p := scaledAffineDirection f hdim
  let A : ℝ := m / 4
  let R : ℝ := M * C ^ 2 / 2 + B * D ^ 3
  have hA : 0 < A := by dsimp [A]; positivity
  have hcont : ContinuousAt p z := (scaledAffineDirection_local_asymptotics hdim hf hg hpos).2.2.2
  have hpz : p z = 0 := scaledAffineDirection_of_stationary f hdim z hg
  have ht : Tendsto (fun x => x + p x) (𝓝 z) (𝓝 z) := by
    convert! (continuousAt_id.add hcont).tendsto using 1
    simp [hpz]
  have hecont : ContinuousAt (fun x : E => ‖x - z‖) z := (continuous_id.sub continuous_const).norm.continuousAt
  have he1 : ∀ᶠ x in 𝓝 z, ‖x - z‖ < 1 := hecont.eventually_lt_const (by simp)
  have heN : ∀ᶠ x in 𝓝 z, (B / m) * ‖x - z‖ < 1 / 2 :=
    (hecont.const_mul (B / m)).eventually_lt_const (by norm_num)
  have heR : ∀ᶠ x in 𝓝 z, R * ‖x - z‖ < (1 / 2 - sigma) * A :=
    (hecont.const_mul R).eventually_lt_const (by simpa using mul_pos (sub_pos.mpr hsigma) hA)
  have hmem : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball z r := Metric.ball_mem_nhds z hr
  have hmem0 : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball z r0 := Metric.ball_mem_nhds z hr0
  have hnext : ∀ᶠ x in 𝓝 z, x + p x ∈ Metric.ball z r := ht.eventually (Metric.ball_mem_nhds z hr)
  filter_upwards [hmem, hmem0, hnext, he1, heN, heR] with x hx hx0 hy he1 heN heR
  let e := ‖x - z‖
  let a := ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ
  have he0 : 0 ≤ e := norm_nonneg _
  have he1' : e ≤ 1 := he1.le
  have hf' : ∀ y ∈ Metric.ball z r, ContDiffAt ℝ 3 f y := fun y hy => (hb y hy).1
  have hB : ∀ y ∈ Metric.ball z r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ B := fun y hy => (hb y hy).2.2.2
  have hco : ∀ u : E, m * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫_ℝ := by
    simpa only [hessianOperator_inner] using (hb x hx).2.1
  let Q := positiveOperatorEquiv (hessianOperator f x) (coercive_operator_strict _ hm hco)
  have hQ : Q.toContinuousLinearMap = hessianOperator f x := rfl
  have hn := newtonDirection_error_bound hf' hB hm hB0.le (convex_ball z r)
    (Metric.mem_ball_self hr) hx hg (hb x hx).2.1
  have hdn : e / 2 ≤ ‖newtonDirection f x‖ := by
    have hh : e ≤ ‖(x - z) + newtonDirection f x‖ + ‖newtonDirection f x‖ := by
      calc
        _ = ‖((x - z) + newtonDirection f x) - newtonDirection f x‖ := by dsimp [e]; congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hmule := mul_le_mul_of_nonneg_right heN.le he0
    change (B / m) * e * e ≤ (1 / 2) * e at hmule
    change ‖(x - z) + newtonDirection f x‖ ≤ B / m * e ^ 2 at hn
    nlinarith
  have ha : A * e ^ 2 ≤ a := by
    have hh := hco (newtonDirection f x)
    rw [newtonDirection_energy f x Q hQ] at hh
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ e / 2) (norm_nonneg _)).mpr hdn
    have hmuls := mul_le_mul_of_nonneg_left hs hm.le
    dsimp [A, a]
    nlinarith
  obtain ⟨hdelta, _, hpn⟩ := hp x hx0
  have henergy : ⟪hessianOperator f x (p x), p x⟫_ℝ ≤ a + M * C ^ 2 * e ^ 4 := by
    rw [scaledAffineDirection_energy f x hdim ((hf' x hx).of_le (by norm_num)) Q hQ]
    apply add_le_add_right
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖p x - newtonDirection f x‖ ^ 2 := hessian_energy_norm_bound f x _
      _ ≤ M * (C * e ^ 2) ^ 2 := by
        apply mul_le_mul (hb x hx).2.2.1
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdelta) (sq_nonneg _) hM0.le
      _ = _ := by ring
  have htaylor := objective_second_order_remainder_le hf' hB hB0.le (convex_ball z r) hx hy
  simp only [add_sub_cancel_left] at htaylor
  have hslope : ⟪gradient f x, p x⟫_ℝ = -a := scaledAffineDirection_slope f x hdim
  rw [hslope] at htaylor
  have hcube : ‖p x‖ ^ 3 ≤ (D * e) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hpn 3
  have hrem : f (x + p x) - f x + a - (1 / 2) * ⟪hessianOperator f x (p x), p x⟫_ℝ ≤
      B * D ^ 3 * e ^ 3 := by
    have hh := (le_abs_self _).trans htaylor
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hcube hB0.le)
    convert hh' using 1 <;> ring
  have hbudget : (M * C ^ 2 / 2) * e ^ 4 + B * D ^ 3 * e ^ 3 ≤ (1 / 2 - sigma) * a := by
    have hpow : e ^ 4 ≤ e ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left he1' (pow_nonneg he0 3)
      nlinarith
    calc
      _ ≤ (M * C ^ 2 / 2) * e ^ 3 + B * D ^ 3 * e ^ 3 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hpow (by positivity)) _
      _ = (R * e) * e ^ 2 := by dsimp [R]; ring
      _ ≤ ((1 / 2 - sigma) * A) * e ^ 2 := mul_le_mul_of_nonneg_right heR.le (sq_nonneg _)
      _ = (1 / 2 - sigma) * (A * e ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hsigma.le)
  change f (x + p x) ≤ f x - sigma * a
  nlinarith

theorem scaledAffineDirection_eventually_unit_armijo {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u)
    {sigma : ℝ} (hs0 : 0 < sigma) (hs1 : sigma < 1 / 2) :
    ∀ᶠ x in 𝓝 z, Armijo f (gradient f) x (scaledAffineDirection f hdim x) 1 sigma := by
  filter_upwards [scaledAffineDirection_eventually_unit_decrease hdim hf hg hpos hs1] with x hx
  refine ⟨by norm_num, hs0, by linarith, ?_⟩
  simpa only [one_smul, mul_one, scaledAffineDirection_slope, mul_neg, sub_eq_add_neg] using hx

end YAND
