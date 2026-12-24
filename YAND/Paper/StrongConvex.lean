import YAND.Paper.StrongClaims
import YAND.Convergence.StrongConvex

namespace YAND.Paper
open Filter
open scoped Topology

theorem armijo_strong_convex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ArmijoStrongConvexClaim E := by
  intro f g L x d initial ratio c lower T μ hf hLip hL ha hr _hr1 hc hc1 hμ hμL hsc h
  obtain ⟨z, hz, huniq⟩ := hf.exists_unique_min hsc hμ
  have hgz := hf.zero_at_min hz
  have hp := hf.strong_convex_pl hsc hμ z
  refine ⟨z, hz, huniq, hgz, ?_, ?_, ?_⟩
  · intro hx k
    have hk := h.stationary_tail (show g (x 0) = 0 by rw [hx, hgz]) k
    simpa [hx] using hk
  · intro k hk
    have hx : x k = z := hf.strong_convex_eq_min hsc hμ hz
      (hp.eq_lower_of_stationary hz hμ hk)
    exact ⟨hx, fun j => (h.stationary_tail hk j).trans hx⟩
  · intro hx
    have hgap : f z < f (x 0) := lt_of_le_of_ne (hz (x 0))
      (fun he => hx (hf.strong_convex_eq_min hsc hμ hz he.symm))
    obtain ⟨hρ, hstep, hgeom⟩ := h.pl_rate hf hLip hL ha hr hc hc1 hz hgap hμ hμL hp
    let ρ := 2 * μ * armijoConstant L c lower T
      (Real.sqrt (2 * (L : ℝ) * (f (x 0) - f z)))
    have hr0 : 0 ≤ 1 - ρ := by dsimp [ρ]; linarith [hρ.2]
    have hr1 : 1 - ρ < 1 := by dsimp [ρ]; linarith [hρ.1]
    have hpoint : ∀ k, ‖x k - z‖ ^ 2 ≤
        (2 / μ) * (f (x 0) - f z) * (1 - ρ) ^ k := by
      intro k
      have hg := hf.strong_convex_gap hsc hgz (x k)
      calc
        _ ≤ (2 * (f (x k) - f z)) / μ := (le_div_iff₀ hμ).mpr (by nlinarith)
        _ ≤ (2 * ((1 - ρ) ^ k * (f (x 0) - f z))) / μ :=
          div_le_div_of_nonneg_right (by linarith [hgeom k]) hμ.le
        _ = _ := by ring
    have hgrad : ∀ k, ‖g (x k)‖ ^ 2 ≤
        2 * (L : ℝ) * (f (x 0) - f z) * (1 - ρ) ^ k := by
      intro k
      calc
        _ ≤ 2 * (L : ℝ) * (f (x k) - f z) := hf.norm_sq_le_gap hLip hL hz (x k)
        _ ≤ 2 * (L : ℝ) * ((1 - ρ) ^ k * (f (x 0) - f z)) :=
          mul_le_mul_of_nonneg_left (hgeom k) (by positivity)
        _ = _ := by ring
    have hC : 0 ≤ (2 / μ) * (f (x 0) - f z) := by positivity
    have hD : 0 ≤ 2 * (L : ℝ) * (f (x 0) - f z) := by positivity
    have hq : 0 < Real.sqrt (1 - ρ) ∧ Real.sqrt (1 - ρ) < 1 := by
      constructor
      · apply Real.sqrt_pos.mpr
        dsimp [ρ]; linarith [hρ.2]
      · simpa using Real.sqrt_lt_sqrt hr0 hr1
    have hxt : Tendsto x atTop (𝓝 z) := tendsto_iff_norm_sub_tendsto_zero.mpr
      (norm_tendsto_zero_of_sq_le_geometric hC hr0 hr1 hpoint)
    refine ⟨hρ, hstep, hgeom, hpoint, hgrad, hq,
      fun k => norm_le_sqrt_geometric hC hr0 (hpoint k),
      fun k => norm_le_sqrt_geometric hD hr0 (hgrad k), hxt, ?_⟩
    simpa [hgz] using hLip.continuous.continuousAt.tendsto.comp hxt

end YAND.Paper
