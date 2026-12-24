import YAND.Core.WolfeRun
import YAND.Descent.Angle
import YAND.Convergence.GlobalArmijo

open Filter
open scoped Topology BigOperators
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Wolfe.step_lower {f : E → ℝ} {g : E → E} {L : NNReal}
    {x d : E} {a c₁ c₂ : ℝ} (h : Wolfe f g x d a c₁ c₂)
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ))
    (hd : IsDescentDirection g x d) :
    (1 - c₂) * (-inner (𝕜 := ℝ) (g x) d) / ((L : ℝ) * ‖d‖ ^ 2) ≤ a := by
  have hnorm : ‖g (x + a • d) - g x‖ ≤ (L : ℝ) * (a * ‖d‖) := by
    simpa [dist_eq_norm, norm_smul, abs_of_pos h.1.1] using hLip.dist_le_mul (x + a • d) x
  have hi := real_inner_le_norm (g (x + a • d) - g x) d
  have hm := mul_le_mul_of_nonneg_right hnorm (norm_nonneg d)
  rw [inner_sub_left] at hi
  apply (div_le_iff₀ (mul_pos hL hd.norm_sq_pos)).mpr
  nlinarith [h.2.2.2]

theorem Wolfe.zoutendijk_decrease {f : E → ℝ} {g : E → E} {L : NNReal}
    {x d : E} {a c₁ c₂ : ℝ} (h : Wolfe f g x d a c₁ c₂)
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ))
    (hd : IsDescentDirection g x d) :
    c₁ * (1 - c₂) / (L : ℝ) * (descentCosine (g x) d) ^ 2 * ‖g x‖ ^ 2 ≤
      f x - f (x + a • d) := by
  have hg : g x ≠ 0 := by intro hz; simp [IsDescentDirection, hz] at hd
  have ha := h.step_lower hLip hL hd
  have hm := mul_le_mul_of_nonneg_left ha
    (mul_nonneg h.1.2.1.le (neg_nonneg.mpr hd.le))
  have he : c₁ * (-inner (𝕜 := ℝ) (g x) d) *
      ((1 - c₂) * (-inner (𝕜 := ℝ) (g x) d) / ((L : ℝ) * ‖d‖ ^ 2)) =
      c₁ * (1 - c₂) / (L : ℝ) * (inner (𝕜 := ℝ) (g x) d) ^ 2 / ‖d‖ ^ 2 := by ring
  rw [he] at hm
  rw [mul_assoc (c₁ * (1 - c₂) / (L : ℝ)), descentCosine_sq_mul_norm_sq hg]
  rw [← mul_div_assoc]
  nlinarith [h.1.2.2.2]

theorem WolfeRun.weighted_decrease {f : E → ℝ} {g : E → E} {x d : ℕ → E}
    {c₁ c₂ : ℝ} (h : WolfeRun f g x d c₁ c₂) {L : NNReal}
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ)) (k : ℕ) :
    c₁ * (1 - c₂) / (L : ℝ) *
      (descentCosine (g (x k)) (d k) * ‖g (x k)‖) ^ 2 ≤ f (x k) - f (x (k+1)) := by
  by_cases hk : g (x k) = 0
  · simp [hk, h.stopped k hk]
  obtain ⟨a, ha, hx⟩ := h.step k hk
  rw [hx]
  convert ha.zoutendijk_decrease hLip hL (h.descent k hk) using 1
  ring

theorem WolfeRun.uniform_decrease {f : E → ℝ} {g : E → E} {x d : ℕ → E}
    {c₁ c₂ c : ℝ} (h : WolfeRun f g x d c₁ c₂) {L : NNReal}
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hc : 0 < c) (hangle : ∀ k, g (x k) ≠ 0 → c ≤ descentCosine (g (x k)) (d k))
    (k : ℕ) :
    (c₁ * (1 - c₂) / (L : ℝ) * c ^ 2) * ‖g (x k)‖ ^ 2 ≤
      f (x k) - f (x (k+1)) := by
  by_cases hk : g (x k) = 0
  · simp [hk, h.stopped k hk]
  have hs : c ^ 2 ≤ (descentCosine (g (x k)) (d k)) ^ 2 := by
    nlinarith [hangle k hk]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (le_of_lt (div_pos (mul_pos hc₁ (sub_pos.mpr hc₂)) hL)))
    (sq_nonneg ‖g (x k)‖)
  nlinarith [h.weighted_decrease hLip hL k]

theorem sum_sq_le_gap_div {v q : ℕ → ℝ} {κ b : ℝ} (hκ : 0 < κ)
    (hlower : ∀ k, b ≤ v k) (hdec : ∀ k, κ * (q k) ^ 2 ≤ v k - v (k + 1))
    (N : ℕ) : ∑ k ∈ Finset.range N, (q k)^2 ≤ (v 0 - b) / κ := by
  apply (le_div_iff₀ hκ).mpr
  nlinarith [sum_sq_le_gap hdec N, hlower N]

theorem tsum_sq_le_gap {v q : ℕ → ℝ} {κ b : ℝ} (hκ : 0 < κ)
    (hlower : ∀ k, b ≤ v k) (hdec : ∀ k, κ * (q k) ^ 2 ≤ v k - v (k + 1)) :
    ∑' k, (q k)^2 ≤ (v 0 - b) / κ :=
  Real.tsum_le_of_sum_range_le (fun k => sq_nonneg (q k)) (sum_sq_le_gap_div hκ hlower hdec)

theorem best_iterate_of_decrease {v q : ℕ → ℝ} {κ b : ℝ} (hκ : 0 < κ)
    (hq : ∀ k, 0 ≤ q k) (hlower : ∀ k, b ≤ v k)
    (hdec : ∀ k, κ * (q k) ^ 2 ≤ v k - v (k + 1)) {K : ℕ} (hK : 0 < K) :
    ∃ j < K, (∀ i < K, q j ≤ q i) ∧
      q j ≤ Real.sqrt ((v 0 - b) / κ) / Real.sqrt K := by
  obtain ⟨j, hj, hmin⟩ := (Finset.range K).exists_min_image q ⟨0, Finset.mem_range.mpr hK⟩
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have havg : (K : ℝ) * (q j)^2 ≤ ∑ i ∈ Finset.range K, (q i)^2 := by
    calc
      _ = ∑ _i ∈ Finset.range K, (q j)^2 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by nlinarith [hmin i hi, hq j, hq i])
  have hbound : (q j)^2 ≤ ((v 0 - b) / κ) / K := by
    apply (le_div_iff₀ hk).mpr
    nlinarith [sum_sq_le_gap_div hκ hlower hdec K]
  refine ⟨j, Finset.mem_range.mp hj, fun i hi => hmin i (Finset.mem_range.mpr hi), ?_⟩
  have hgap : 0 ≤ (v 0 - b) / κ := div_nonneg (sub_nonneg.mpr (hlower 0)) hκ.le
  simpa only [Real.sqrt_div hgap] using Real.le_sqrt_of_sq_le hbound

theorem WolfeRun.global_convergence {f : E → ℝ} {g : E → E} {x d : ℕ → E}
    {c₁ c₂ c : ℝ} (h : WolfeRun f g x d c₁ c₂) {L : NNReal}
    (hLip : LipschitzWith L g) (hL : 0 < (L : ℝ)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hc : 0 < c) (hangle : ∀ k, g (x k) ≠ 0 → c ≤ descentCosine (g (x k)) (d k))
    (hbdd : BddBelow (Set.range f)) :
    Summable (fun k => (descentCosine (g (x k)) (d k))^2 * ‖g (x k)‖^2) ∧
    (∑' k, (descentCosine (g (x k)) (d k))^2 * ‖g (x k)‖^2) ≤
      (L : ℝ) * (f (x 0) - sInf (Set.range f)) / (c₁ * (1-c₂)) ∧
    Summable (fun k => ‖g (x k)‖^2) ∧
    Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0) ∧
    (∃ v : ℝ, Tendsto (f ∘ x) atTop (𝓝 v)) ∧
    (∀ K : ℕ, 0 < K → ∃ j < K, (∀ i < K, ‖g (x j)‖ ≤ ‖g (x i)‖) ∧
      ‖g (x j)‖ ≤ Real.sqrt ((L : ℝ) * (f (x 0) - sInf (Set.range f)) /
        (c₁ * (1-c₂) * c^2)) / Real.sqrt K) := by
  have hb : ∀ k, sInf (Set.range f) ≤ f (x k) := fun k => csInf_le hbdd ⟨x k, rfl⟩
  have hwpos : 0 < c₁ * (1-c₂) / (L : ℝ) := div_pos (mul_pos hc₁ (sub_pos.mpr hc₂)) hL
  have hpos : 0 < c₁ * (1-c₂) / (L : ℝ) * c^2 := mul_pos hwpos (sq_pos_of_pos hc)
  have hwdec := h.weighted_decrease hLip hL
  have hdec := h.uniform_decrease hLip hL hc₁ hc₂ hc hangle
  have hws := summable_sq_of_decrease hwpos hb hwdec
  have hwb := tsum_sq_le_gap hwpos hb hwdec
  have hs := summable_sq_of_decrease hpos hb hdec
  have ha : Antitone (f ∘ x) := by
    apply antitone_nat_of_succ_le
    intro k
    have := hdec k
    have := mul_nonneg hpos.le (sq_nonneg ‖g (x k)‖)
    dsimp
    linarith
  have he : (f (x 0) - sInf (Set.range f)) / (c₁ * (1-c₂) / (L : ℝ)) =
      (L : ℝ) * (f (x 0) - sInf (Set.range f)) / (c₁ * (1-c₂)) := by field_simp
  have he' : (f (x 0) - sInf (Set.range f)) / (c₁ * (1-c₂) / (L : ℝ) * c^2) =
      (L : ℝ) * (f (x 0) - sInf (Set.range f)) / (c₁ * (1-c₂) * c^2) := by field_simp
  refine ⟨?_, ?_, hs, tendsto_norm_zero_of_summable_sq hs,
    ⟨⨅ k, f (x k), tendsto_atTop_ciInf ha ?_⟩, ?_⟩
  · simpa only [mul_pow] using hws
  · simpa only [mul_pow, he] using hwb
  · exact ⟨sInf (Set.range f), fun y ⟨k, hk⟩ => hk ▸ hb k⟩
  · intro K hK
    simpa only [he'] using best_iterate_of_decrease hpos (fun k => norm_nonneg (g (x k))) hb hdec hK

end YAND
