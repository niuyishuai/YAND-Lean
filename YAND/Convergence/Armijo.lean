import YAND.Core.Smooth
import YAND.Core.Backtracking

/-!
Armijo backtracking from genuine L-smoothness. The quadratic model and the
small-step acceptance interval are proved, not assumed in the final results.
The first accepted step retains the initial-trial term of Lemma 7.4.
-/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L : NNReal} {x d : E}

/-- Strict descent guarantees the nonzero denominator used by the step bound. -/
theorem IsDescentDirection.norm_sq_pos (hd : IsDescentDirection g x d) :
    0 < ‖d‖ ^ 2 := by
  have hd0 : d ≠ 0 := by
    intro h
    simp [IsDescentDirection, h] at hd
  exact sq_pos_of_pos (norm_pos_iff.mpr hd0)

/-- Every positive step below the smoothness threshold satisfies Armijo. -/
theorem armijo_of_step_le (hf : HasGradientFieldOn f g Set.univ)
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ))
    (hd : IsDescentDirection g x d) {c a : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < a)
    (hbound : a ≤ 2 * (1 - c) * (-inner (𝕜 := ℝ) (g x) d) /
      ((L : ℝ) * ‖d‖ ^ 2)) : Armijo f g x d a c := by
  refine ⟨ha, hc, hc1, ?_⟩
  have hden := mul_pos hL hd.norm_sq_pos
  have hmul := (le_div_iff₀ hden).mp hbound
  have hscaled := mul_le_mul_of_nonneg_left hmul ha.le
  have hmodel := hf.ray_quadratic_upper_bound hLip x d a
  nlinarith

/-- Genuine smoothness closes the small-step hypothesis of finite backtracking. -/
theorem exists_firstArmijoIndex_of_smooth (hf : HasGradientFieldOn f g Set.univ)
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ))
    (hd : IsDescentDirection g x d) {initial ratio c : ℝ}
    (hi : 0 < initial) (hr : 0 < ratio) (hr1 : ratio < 1)
    (hc : 0 < c) (hc1 : c < 1) :
    ∃ m, FirstArmijoIndex f g x d initial ratio c m := by
  have ht : 0 < 2 * (1 - c) * (-inner (𝕜 := ℝ) (g x) d) /
      ((L : ℝ) * ‖d‖ ^ 2) :=
    div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hc1)) (neg_pos.mpr hd))
      (mul_pos hL hd.norm_sq_pos)
  exact exists_firstArmijoIndex hi hr hr1 ht
    (fun a ha hb => armijo_of_step_le hf hLip hL hd hc hc1 ha hb)

/-- Both estimates of Lemma 7.4 for any first accepted backtracking step. -/
theorem FirstArmijoIndex.smooth_bounds {initial ratio c : ℝ} {m : ℕ}
    (h : FirstArmijoIndex f g x d initial ratio c m)
    (hf : HasGradientFieldOn f g Set.univ)
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ))
    (hd : IsDescentDirection g x d)
    (hi : 0 < initial) (hr : (1 / 2 : ℝ) ≤ ratio) :
    min initial ((1 - c) / (L : ℝ) * (-inner (𝕜 := ℝ) (g x) d) / ‖d‖ ^ 2) ≤
      backtrackingStep initial ratio m ∧
    f (x + backtrackingStep initial ratio m • d) ≤
      f x - c * min (-initial * inner (𝕜 := ℝ) (g x) d)
        ((1 - c) / (L : ℝ) * (inner (𝕜 := ℝ) (g x) d) ^ 2 / ‖d‖ ^ 2) := by
  have hc : 0 < c := h.1.2.1
  have hc1 : c < 1 := h.1.2.2.1
  have hr0 : 0 < ratio := by linarith
  have hd2 := hd.norm_sq_pos
  let b := (1 - c) / (L : ℝ) * (-inner (𝕜 := ℝ) (g x) d) / ‖d‖ ^ 2
  have hb : 0 < b :=
    div_pos (mul_pos (div_pos (sub_pos.mpr hc1) hL) (neg_pos.mpr hd)) hd2
  have hthreshold :
      2 * (1 - c) * (-inner (𝕜 := ℝ) (g x) d) / ((L : ℝ) * ‖d‖ ^ 2) =
        2 * b := by
    dsimp [b]
    field_simp
  have hraw := h.lower_bound hi hr0
    (fun a ha hb => armijo_of_step_le hf hLip hL hd hc hc1 ha hb)
  rw [hthreshold] at hraw
  have hb_ratio : b ≤ ratio * (2 * b) := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * ratio - 1 by linarith) hb.le]
  have hlower : min initial b ≤ backtrackingStep initial ratio m :=
    (min_le_min_left initial hb_ratio).trans hraw
  refine ⟨hlower, ?_⟩
  have hscaled :
      min (-initial * inner (𝕜 := ℝ) (g x) d)
        ((1 - c) / (L : ℝ) * (inner (𝕜 := ℝ) (g x) d) ^ 2 / ‖d‖ ^ 2) ≤
      backtrackingStep initial ratio m * (-inner (𝕜 := ℝ) (g x) d) := by
    calc
      _ = min initial b * (-inner (𝕜 := ℝ) (g x) d) := by
        rw [min_mul_of_nonneg _ _ (neg_nonneg.mpr hd.le)]
        simp only [b]
        congr 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlower (neg_nonneg.mpr hd.le)
  have hscaled_c := mul_le_mul_of_nonneg_left hscaled hc.le
  have hdecrease := h.1.2.2.2
  nlinarith

end YAND
