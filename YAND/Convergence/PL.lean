import YAND.Convergence.GlobalArmijo

/-! PL function-gap rates with the initial-trial cap. -/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The PL inequality. Analytic results also tie this `g` to the derivative of `f`. -/
def HasPL (f : E → ℝ) (g : E → E) (b μ : ℝ) : Prop :=
  ∀ z, 2 * μ * (f z - b) ≤ ‖g z‖ ^ 2

/-- The exact contraction range in Theorem 7.6 and Corollary 7.8. -/
theorem armijo_rate_bounds {L c lower T G μ : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < lower) (hG : 0 < G)
    (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 < 2 * μ * armijoConstant L c lower T G ∧
      2 * μ * armijoConstant L c lower T G ≤ 1 / 2 := by
  have hκ := armijoConstant_pos (T := T) hL hc hc1 ha hG
  refine ⟨by positivity, ?_⟩
  have hden : L ≤ L * (1 + T ^ 2) := by nlinarith [sq_nonneg T]
  have hquot := div_le_div_of_nonneg_left (sub_nonneg.mpr hc1.le) hL hden
  have hupper : armijoConstant L c lower T G ≤ c * ((1 - c) / L) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hquot) hc.le
  have hscaled := mul_le_mul_of_nonneg_right hupper hL.le
  have heq : c * ((1 - c) / L) * L = c * (1 - c) := by field_simp
  rw [heq] at hscaled
  have hmu := mul_le_mul_of_nonneg_right hμL hκ.le
  nlinarith [sq_nonneg (c - 1 / 2)]

/-- One half maximizes the displayed guarantee on the restricted interval (0, 1/2]. -/
theorem armijoConstant_le_half {L c lower T G : ℝ} (hL : 0 < L)
    (ha : 0 < lower) (hG : 0 < G) (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    armijoConstant L c lower T G ≤ armijoConstant L (1 / 2) lower T G := by
  unfold armijoConstant
  rw [mul_min_of_nonneg _ _ hc.le,
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply min_le_min
  · exact mul_le_mul_of_nonneg_right hc2 (div_nonneg ha.le hG.le)
  · rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (c - 1 / 2)]

theorem armijo_rate_half {L lower T G μ : ℝ} (hL : 0 < L) :
    2 * μ * armijoConstant L (1 / 2) lower T G =
      μ * min (lower / G) (1 / (2 * L * (1 + T ^ 2))) := by
  have hden : 1 + T ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hfrac : (1 - (1 / 2 : ℝ)) / (L * (1 + T ^ 2)) =
      1 / (2 * L * (1 + T ^ 2)) := by
    field_simp
    norm_num
  simp only [armijoConstant, hfrac]
  ring

namespace NormalizedArmijoRun

variable {f : E → ℝ} {g : E → E} {x d : ℕ → E} {initial : ℕ → ℝ}
variable {ratio c lower T : ℝ}

/-- Contraction and geometric function-gap estimates for the actual Armijo run. -/
theorem pl_rate (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : (1 / 2 : ℝ) ≤ ratio)
    (hc : 0 < c) (hc1 : c < 1) {b μ : ℝ} (hb : ∀ z, b ≤ f z)
    (hgap : b < f (x 0)) (hμ : 0 < μ) (hμL : μ ≤ (L : ℝ)) (hPL : HasPL f g b μ) :
    let κ := armijoConstant L c lower T (Real.sqrt (2 * (L : ℝ) * (f (x 0) - b)))
    (0 < 2 * μ * κ ∧ 2 * μ * κ ≤ 1 / 2) ∧
    (∀ k, f (x (k + 1)) - b ≤ (1 - 2 * μ * κ) * (f (x k) - b)) ∧
    (∀ k, f (x k) - b ≤ (1 - 2 * μ * κ) ^ k * (f (x 0) - b)) := by
  dsimp only
  let G := Real.sqrt (2 * (L : ℝ) * (f (x 0) - b))
  let κ := armijoConstant L c lower T G
  have hG : 0 < G := Real.sqrt_pos.mpr (by positivity)
  have hκ : 0 < κ := armijoConstant_pos hL hc hc1 ha hG
  have hρ := armijo_rate_bounds (T := T) hL hc hc1 ha hG hμ hμL
  have hdec := h.paper_decrease hf hLip hL ha hr hb hgap
  have hstep (k : ℕ) : f (x (k + 1)) - b ≤ (1 - 2 * μ * κ) * (f (x k) - b) := by
    have hp := mul_le_mul_of_nonneg_left (hPL (x k)) hκ.le
    have hd : κ * ‖g (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := hdec k
    nlinarith
  refine ⟨hρ, hstep, fun k => ?_⟩
  exact le_geom (u := fun j => f (x j) - b)
    (by linarith [hρ.2] : 0 ≤ 1 - 2 * μ * κ) k (fun j _ => hstep j)

end NormalizedArmijoRun

omit [InnerProductSpace ℝ E] in
/-- Under PL, exact stationarity is optimality; convexity and attainment are not assumed. -/
theorem HasPL.eq_lower_of_stationary {f : E → ℝ} {g : E → E} {b μ : ℝ}
    (hPL : HasPL f g b μ) (hb : ∀ z, b ≤ f z) (hμ : 0 < μ)
    {z : E} (hz : g z = 0) : f z = b := by
  have hp := hPL z
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hp
  nlinarith [hb z]

end YAND
