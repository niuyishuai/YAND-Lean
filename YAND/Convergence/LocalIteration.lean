import YAND.Convergence.QuadraticSequence
import YAND.Convergence.ScaledNewtonAsymptotics

open Filter Module
open scoped ContDiff Topology
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaledAffineDirection_step_error (f : E → ℝ)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (x z : E) {C D K lam : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (he : ‖(x - z) + scaledAffineDirection f hdim x‖ ≤ C * ‖x - z‖ ^ 2)
    (hp : ‖scaledAffineDirection f hdim x‖ ≤ D * ‖x - z‖)
    (hlam : gradient f x ≠ 0 → |lam - 1| ≤ K * ‖x - z‖) :
    ‖x + lam • scaledAffineDirection f hdim x - z‖ ≤ (C + K * D) * ‖x - z‖ ^ 2 := by
  by_cases hg : gradient f x = 0
  · rw [scaledAffineDirection_of_stationary f hdim x hg] at he ⊢
    simp only [smul_zero, add_zero] at he ⊢
    apply he.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact le_add_of_nonneg_right (mul_nonneg hK hD)
  · calc
      _ = ‖((x - z) + scaledAffineDirection f hdim x) +
          (lam - 1) • scaledAffineDirection f hdim x‖ := by congr 1; module
      _ ≤ ‖(x - z) + scaledAffineDirection f hdim x‖ +
          ‖(lam - 1) • scaledAffineDirection f hdim x‖ := norm_add_le _ _
      _ ≤ C * ‖x - z‖ ^ 2 + (K * ‖x - z‖) * (D * ‖x - z‖) := by
        apply add_le_add he
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hlam hg) hp (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
      _ = _ := by ring

theorem scaledAffineDirection_local_quadratic {f : E → ℝ} {z : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hg : gradient f z = 0)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (x : ℕ → E) (lam : ℕ → ℝ), ‖x 0 - z‖ < r →
        (∀ k, x (k + 1) = x k + lam k • scaledAffineDirection f hdim (x k)) →
        (∀ k, gradient f (x k) ≠ 0 → |lam k - 1| ≤ K * ‖x k - z‖) →
        (∀ k, ‖x k - z‖ < r) ∧
        (∀ k, ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2) ∧
        Tendsto x atTop (𝓝 z) := by
  obtain ⟨r, C0, D, hr, hC0, hD, hb⟩ := scaledAffineDirection_exists_local_estimates hdim hf hg hpos
  let C := C0 + K * D
  have hC : 0 < C := add_pos_of_pos_of_nonneg hC0 (mul_nonneg hK hD.le)
  let delta := min r (1 / (2 * C))
  have hd : 0 < delta := lt_min hr (by positivity)
  have hCd : C * delta ≤ 1 / 2 := by
    calc
      _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = _ := by field_simp
  refine ⟨delta, C, hd, hC, ?_⟩
  intro x lam hx hupdate hlam
  have hstep : ∀ k, ‖x k - z‖ < delta → ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2 := by
    intro k hk
    have hxr : x k ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hk.trans_le (min_le_left _ _)
    obtain ⟨_, he, hp⟩ := hb (x k) hxr
    rw [hupdate]
    exact scaledAffineDirection_step_error f hdim (x k) z hK hD.le he hp (hlam k)
  obtain ⟨hin, hq, _, ht⟩ := local_quadratic_sequence hC.le hCd hx hstep
  exact ⟨hin, hq, ht⟩

end YAND
