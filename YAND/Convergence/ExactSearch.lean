import YAND.Core.ExactSearch
import YAND.Convergence.PL

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L : NNReal} {x d : E} {a : ℝ}

theorem ExactRayStep.smooth_decrease (hs : ExactRayStep f x d a)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hd : IsDescentDirection g x d) :
    f (x + a • d) ≤ f x - (inner (𝕜 := ℝ) (g x) d) ^ 2 /
      (2 * (L : ℝ) * ‖d‖ ^ 2) := by
  have hn : d ≠ 0 := by intro he; simp [IsDescentDirection, he] at hd
  have hn2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let t := -inner (𝕜 := ℝ) (g x) d / ((L : ℝ) * ‖d‖ ^ 2)
  have ht : 0 < t := div_pos (neg_pos.mpr hd) (mul_pos hL hn2)
  have hm := hs.2 ht.le
  have hu := hf.ray_quadratic_upper_bound hLip x d t
  have he : f x + t * inner (𝕜 := ℝ) (g x) d + (L : ℝ) / 2 * t ^ 2 * ‖d‖ ^ 2 =
      f x - (inner (𝕜 := ℝ) (g x) d) ^ 2 / (2 * (L : ℝ) * ‖d‖ ^ 2) := by
    dsimp [t]
    field_simp
    ring
  rw [he] at hu
  exact hm.trans hu

theorem ExactRayStep.positive (hs : ExactRayStep f x d a)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hd : IsDescentDirection g x d) : 0 < a := by
  have hn : d ≠ 0 := by intro he; simp [IsDescentDirection, he] at hd
  have hdec := hs.smooth_decrease hf hLip hL hd
  have hp : 0 < (inner (𝕜 := ℝ) (g x) d) ^ 2 / (2 * (L : ℝ) * ‖d‖ ^ 2) :=
    div_pos (sq_pos_of_ne_zero (ne_of_lt hd)) (by positivity)
  apply lt_of_le_of_ne hs.1
  intro he
  simp only [← he, zero_smul, add_zero] at hdec
  linarith

theorem ExactRayStep.to_positive_ray (hs : ExactRayStep f x d a)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hd : IsDescentDirection g x d) :
    ExactLineSearchStep f x d a := by
  refine ⟨hs.positive hf hLip hL hd, ?_⟩
  intro b hb
  exact hs.2 (show 0 ≤ b from le_of_lt hb)

theorem ExactRayStep.normalized_decrease (hs : ExactRayStep f x d a)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hg : g x ≠ 0) {T : ℝ}
    (hn : inner (𝕜 := ℝ) (g x) d = -‖g x‖) (hb : ‖d‖ ^ 2 ≤ 1 + T ^ 2) :
    f (x + a • d) ≤ f x - ‖g x‖ ^ 2 / (2 * (L : ℝ) * (1 + T ^ 2)) := by
  have hd : IsDescentDirection g x d := by
    change inner (𝕜 := ℝ) (g x) d < 0
    rw [hn]
    exact neg_neg_of_pos (norm_pos_iff.mpr hg)
  have hdn : d ≠ 0 := by intro he; simp [IsDescentDirection, he] at hd
  have hdec := hs.smooth_decrease hf hLip hL hd
  rw [hn, neg_sq] at hdec
  have hi : ‖g x‖ ^ 2 / (2 * (L : ℝ) * (1 + T ^ 2)) ≤
      ‖g x‖ ^ 2 / (2 * (L : ℝ) * ‖d‖ ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hb (by positivity))
  linarith

namespace NormalizedExactRun
variable {x d : ℕ → E} {T : ℝ}

theorem stationary_tail (h : NormalizedExactRun f g x d T) {k : ℕ}
    (hk : g (x k) = 0) (j : ℕ) : x (k + j) = x k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, h.stopped (k + j) (by rw [ih, hk]), ih]

theorem uniform_decrease (h : NormalizedExactRun f g x d T)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (k : ℕ) :
    ‖g (x k)‖ ^ 2 / (2 * (L : ℝ) * (1 + T ^ 2)) ≤ f (x k) - f (x (k + 1)) := by
  by_cases hk : g (x k) = 0
  · simp [hk, h.stopped k hk]
  · obtain ⟨a, hs, he⟩ := h.step k hk
    have hd := hs.normalized_decrease hf hLip hL hk (h.normalized k hk) (h.direction_bound k hk)
    rw [he]
    linarith

theorem pl_rate (h : NormalizedExactRun f g x d T)
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) {b μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ (L : ℝ))
    (hPL : HasPL f g b μ) :
    let ρ := μ / ((L : ℝ) * (1 + T ^ 2))
    (0 < ρ ∧ ρ ≤ 1) ∧
    (∀ k, f (x (k + 1)) - b ≤ (1 - ρ) * (f (x k) - b)) ∧
    (∀ k, f (x k) - b ≤ (1 - ρ) ^ k * (f (x 0) - b)) := by
  dsimp only
  let ρ := μ / ((L : ℝ) * (1 + T ^ 2))
  have hden : 0 < (L : ℝ) * (1 + T ^ 2) := by positivity
  have hρ : 0 < ρ ∧ ρ ≤ 1 := by
    refine ⟨div_pos hμ hden, (div_le_one hden).mpr ?_⟩
    nlinarith [sq_nonneg T]
  have hs (k : ℕ) : f (x (k + 1)) - b ≤ (1 - ρ) * (f (x k) - b) := by
    have hlo : ρ * (f (x k) - b) ≤ ‖g (x k)‖ ^ 2 / (2 * (L : ℝ) * (1 + T ^ 2)) := by
      calc
        _ = (2 * μ * (f (x k) - b)) / (2 * (L : ℝ) * (1 + T ^ 2)) := by
          dsimp [ρ]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (hPL (x k)) (by positivity)
    have hd := h.uniform_decrease hf hLip hL k
    nlinarith
  exact ⟨hρ, hs, fun k => le_geom (u := fun j => f (x j) - b)
    (sub_nonneg.mpr hρ.2) k (fun j _ => hs j)⟩

end NormalizedExactRun

theorem exact_armijo_rate_comparison {L μ lower T G : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (ha : 0 < lower) (hG : 0 < G) :
    let rA := 2 * μ * armijoConstant L (1 / 2) lower T G
    let rE := μ / (L * (1 + T ^ 2))
    2 * rA ≤ rE ∧
    (rE = 2 * rA ↔ 1 / (2 * L * (1 + T ^ 2)) ≤ lower / G) ∧
    (lower / G < 1 / (2 * L * (1 + T ^ 2)) →
      rE / rA = G / (lower * L * (1 + T ^ 2)) ∧ 2 < rE / rA) := by
  dsimp only
  rw [armijo_rate_half hL]
  have hD : 0 < L * (1 + T ^ 2) := by positivity
  have hid : μ / (L * (1 + T ^ 2)) = 2 * (μ * (1 / (2 * L * (1 + T ^ 2)))) := by
    field_simp
  have hm := min_le_right (lower / G) (1 / (2 * L * (1 + T ^ 2)))
  refine ⟨?_, ?_, ?_⟩
  · rw [hid]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hμ.le) (by norm_num)
  · constructor
    · intro he
      have heq : min (lower / G) (1 / (2 * L * (1 + T ^ 2))) =
          1 / (2 * L * (1 + T ^ 2)) := by rw [hid] at he; nlinarith
      exact min_eq_right_iff.mp heq
    · intro he
      rw [min_eq_right he]
      exact hid
  · intro hsmall
    rw [min_eq_left hsmall.le]
    have heq : μ / (L * (1 + T ^ 2)) / (μ * (lower / G)) =
        G / (lower * L * (1 + T ^ 2)) := by
      field_simp
    refine ⟨heq, ?_⟩
    rw [heq]
    apply (lt_div_iff₀ (show 0 < lower * L * (1 + T ^ 2) by positivity)).mpr
    have hlt := (div_lt_div_iff₀ hG (show 0 < 2 * L * (1 + T ^ 2) by positivity)).mp hsmall
    nlinarith

end YAND
