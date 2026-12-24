import YAND.Convergence.Armijo

open scoped InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem FirstArmijoIndex.normalized_ratio_bounds {f : E → ℝ} {g : E → E}
    {x d : E} {initial ratio c T G : ℝ} {L : NNReal} {m : ℕ}
    (h : FirstArmijoIndex f g x d initial ratio c m)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hi : 0 < initial) (hr : 0 < ratio)
    (hg : g x ≠ 0) (hn : ⟪g x, d⟫_ℝ = -‖g x‖)
    (hd : ‖d‖ ^ 2 ≤ 1 + T ^ 2) (hG : 0 < G) (hgb : ‖g x‖ ≤ G) :
    min initial (2 * ratio * (1 - c) * ‖g x‖ / (L * (1 + T ^ 2))) ≤
        backtrackingStep initial ratio m ∧
      min (c * initial / G) (2 * c * ratio * (1 - c) / (L * (1 + T ^ 2))) *
        ‖g x‖ ^ 2 ≤ f x - f (x + backtrackingStep initial ratio m • d) := by
  have hc := h.1.2.1
  have hc1 := h.1.2.2.1
  have hdesc : IsDescentDirection g x d := by
    change ⟪g x, d⟫_ℝ < 0
    rw [hn]
    exact neg_neg_of_pos (norm_pos_iff.mpr hg)
  have hraw := h.lower_bound hi hr
    (fun a ha hb => armijo_of_step_le hf hLip hL hdesc hc hc1 ha hb)
  rw [hn, neg_neg] at hraw
  have hden := mul_pos hL hdesc.norm_sq_pos
  have ht : 2 * ratio * (1 - c) * ‖g x‖ / (L * (1 + T ^ 2)) ≤
      ratio * (2 * (1 - c) * ‖g x‖ / (L * ‖d‖ ^ 2)) := by
    calc
      _ ≤ 2 * ratio * (1 - c) * ‖g x‖ / (L * ‖d‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden (mul_le_mul_of_nonneg_left hd hL.le)
      _ = _ := by ring
  have hl := (min_le_min_left initial ht).trans hraw
  refine ⟨hl, ?_⟩
  have hleft : (c * initial / G) * ‖g x‖ ^ 2 ≤ c * ‖g x‖ * initial := by
    have hquot := (div_le_one hG).mpr hgb
    calc
      _ = c * initial * (‖g x‖ / G) * ‖g x‖ := by ring
      _ ≤ c * initial * 1 * ‖g x‖ := by gcongr
      _ = _ := by ring
  have hright : (2 * c * ratio * (1 - c) / (L * (1 + T ^ 2))) * ‖g x‖ ^ 2 =
      c * ‖g x‖ * (2 * ratio * (1 - c) * ‖g x‖ / (L * (1 + T ^ 2))) := by ring
  have hmin := min_le_min hleft (le_of_eq hright)
  rw [← min_mul_of_nonneg _ _ (sq_nonneg ‖g x‖),
    ← mul_min_of_nonneg _ _ (mul_nonneg hc.le (norm_nonneg _))] at hmin
  have hh := hmin.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg hc.le (norm_nonneg _)))
  have ha := h.1.2.2.2
  rw [hn] at ha
  nlinarith

noncomputable def hybridArmijoConstant (L c initial ratio T G : ℝ) : ℝ :=
  min (c / L) (min (c * initial / G) (2 * c * ratio * (1 - c) / (L * (1 + T ^ 2))))

theorem hybridArmijoConstant_pos {L c initial ratio T G : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hi : 0 < initial)
    (hr : 0 < ratio) (hG : 0 < G) : 0 < hybridArmijoConstant L c initial ratio T G := by
  unfold hybridArmijoConstant
  apply lt_min (div_pos hc hL)
  apply lt_min (div_pos (mul_pos hc hi) hG)
  exact div_pos (by positivity) (by positivity)

theorem hybridArmijo_rate_bounds {L c initial ratio T G mu : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hc2 : c < 1 / 2) (hi : 0 < initial)
    (hr : 0 < ratio) (hG : 0 < G) (hm : 0 < mu) (hmL : mu ≤ L) :
    0 < 2 * mu * hybridArmijoConstant L c initial ratio T G ∧
      2 * mu * hybridArmijoConstant L c initial ratio T G < 1 := by
  have hk := hybridArmijoConstant_pos (T := T) hL hc (by linarith) hi hr hG
  refine ⟨by positivity, ?_⟩
  have hupper : hybridArmijoConstant L c initial ratio T G ≤ c / L := min_le_left _ _
  have hq := (le_div_iff₀ hL).mp hupper
  have hm := mul_le_mul_of_nonneg_right hmL hk.le
  nlinarith

end YAND
