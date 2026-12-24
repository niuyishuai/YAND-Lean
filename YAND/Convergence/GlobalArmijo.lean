import YAND.Core.Iteration
import YAND.Convergence.Armijo
import YAND.Convergence.GradientBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter
open scoped Topology BigOperators

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem armijoConstant_pos {L c lower T G : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hc1 : c < 1) (ha : 0 < lower) (hG : 0 < G) :
    0 < armijoConstant L c lower T G := by
  unfold armijoConstant
  exact mul_pos hc (lt_min (div_pos ha hG)
    (div_pos (sub_pos.mpr hc1) (mul_pos hL (by positivity))))

variable {f : E → ℝ} {g : E → E} {x d : ℕ → E} {initial : ℕ → ℝ}
variable {ratio c lower T : ℝ}

namespace NormalizedArmijoRun

theorem descent (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {k : ℕ} (hk : g (x k) ≠ 0) : IsDescentDirection g (x k) (d k) := by
  change inner (𝕜 := ℝ) (g (x k)) (d k) < 0
  rw [h.normalized k hk]
  exact neg_neg_of_pos (norm_pos_iff.mpr hk)

theorem strict_decrease (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {k : ℕ} (hk : g (x k) ≠ 0) : f (x (k + 1)) < f (x k) := by
  obtain ⟨m, hm, hx⟩ := h.step k hk
  rw [hx]
  exact hm.1.strict_decrease (h.descent hk)

theorem antitone (h : NormalizedArmijoRun f g x d initial ratio c lower T) :
    Antitone (f ∘ x) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hk : g (x k) = 0
  · simp [h.stopped k hk]
  · exact (h.strict_decrease hk).le

theorem sublevel (h : NormalizedArmijoRun f g x d initial ratio c lower T) (k : ℕ) :
    f (x k) ≤ f (x 0) := h.antitone (Nat.zero_le k)

theorem stationary_tail (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {k : ℕ} (hk : g (x k) = 0) (j : ℕ) : x (k + j) = x k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, h.stopped (k + j) (by simpa [ih] using hk), ih]

/-- Genuine smoothness proves finite backtracking at every moving iterate. -/
theorem finite_backtracking (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : 0 < ratio) (hr1 : ratio < 1)
    (hc : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : g (x k) ≠ 0) :
    ∃ m, FirstArmijoIndex f g (x k) (d k) (initial k) ratio c m :=
  exists_firstArmijoIndex_of_smooth hf hLip hL (h.descent hk)
    (ha.trans_le (h.initial_bound k)) hr hr1 hc hc1

/-- Uniform quadratic decrease, including the stationary extension. -/
theorem uniform_decrease (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : (1 / 2 : ℝ) ≤ ratio)
    {G : ℝ} (hG : 0 < G) (hbound : ∀ k, ‖g (x k)‖ ≤ G) (k : ℕ) :
    armijoConstant L c lower T G * ‖g (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  by_cases hk : g (x k) = 0
  · simp [hk, h.stopped k hk]
  obtain ⟨m, hm, hx⟩ := h.step k hk
  have hc : 0 < c := hm.1.2.1
  have hc1 : c < 1 := hm.1.2.2.1
  have hd := h.descent hk
  have hs := (hm.smooth_bounds hf hLip hL hd (ha.trans_le (h.initial_bound k)) hr).2
  rw [h.normalized k hk, neg_sq, neg_mul_neg] at hs
  have hleft : lower / G * ‖g (x k)‖ ^ 2 ≤ initial k * ‖g (x k)‖ := by
    calc
      _ = lower * (‖g (x k)‖ / G) * ‖g (x k)‖ := by ring
      _ ≤ lower * 1 * ‖g (x k)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_one hG).mpr (hbound k)) ha.le) (norm_nonneg _)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (h.initial_bound k) (norm_nonneg (g (x k)))
  have hright : (1 - c) / ((L : ℝ) * (1 + T ^ 2)) * ‖g (x k)‖ ^ 2 ≤
      (1 - c) / (L : ℝ) * ‖g (x k)‖ ^ 2 / ‖d k‖ ^ 2 := by
    calc
      _ = ((1 - c) / (L : ℝ) * ‖g (x k)‖ ^ 2) / (1 + T ^ 2) := by
        rw [div_mul_eq_div_div]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hc1.le) hL.le) (sq_nonneg _))
        hd.norm_sq_pos (h.direction_bound k hk)
  have hmin := min_le_min hleft hright
  rw [← min_mul_of_nonneg _ _ (sq_nonneg ‖g (x k)‖)] at hmin
  have hh := mul_le_mul_of_nonneg_left hmin hc.le
  rw [← hx] at hs
  dsimp [armijoConstant]
  nlinarith

end NormalizedArmijoRun

/-- The telescope underlying the global convergence and rate estimates. -/
theorem sum_sq_le_gap {v q : ℕ → ℝ} {κ : ℝ}
    (hdec : ∀ k, κ * (q k) ^ 2 ≤ v k - v (k + 1)) (N : ℕ) :
    κ * ∑ k ∈ Finset.range N, (q k) ^ 2 ≤ v 0 - v N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [hdec N]

theorem summable_sq_of_decrease {v q : ℕ → ℝ} {κ b : ℝ} (hκ : 0 < κ)
    (hlower : ∀ k, b ≤ v k) (hdec : ∀ k, κ * (q k) ^ 2 ≤ v k - v (k + 1)) :
    Summable (fun k => (q k) ^ 2) := by
  apply summable_of_sum_range_le (fun k => sq_nonneg (q k)) (c := (v 0 - b) / κ)
  intro N
  apply (le_div_iff₀ hκ).mpr
  have hs := sum_sq_le_gap hdec N
  nlinarith [hlower N]

omit [InnerProductSpace ℝ E] in
theorem tendsto_norm_zero_of_summable_sq {u : ℕ → E}
    (hs : Summable (fun k => ‖u k‖ ^ 2)) :
    Tendsto (fun k => ‖u k‖) atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt

omit [InnerProductSpace ℝ E] in
theorem stationary_of_subsequence {g : E → E} {x : ℕ → E}
    (hg : Continuous g) (hzero : Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0))
    {z : E} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (x ∘ φ) atTop (𝓝 z)) :
    g z = 0 := by
  apply norm_eq_zero.mp
  exact tendsto_nhds_unique ((hg.tendsto z |>.comp hx).norm)
    (hzero.comp hφ.tendsto_atTop)

namespace NormalizedArmijoRun

/-- The manuscript's precise constant, without assuming an attained infimum. -/
theorem paper_decrease (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : (1 / 2 : ℝ) ≤ ratio)
    {b : ℝ} (hb : ∀ z, b ≤ f z) (hgap : b < f (x 0)) :
    ∀ k, armijoConstant L c lower T (Real.sqrt (2 * (L : ℝ) * (f (x 0) - b))) *
      ‖g (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  exact h.uniform_decrease hf hLip hL ha hr
    (Real.sqrt_pos.mpr (by positivity))
    (fun k => hf.norm_le_initial_gap_sqrt hLip hL hb (x k) (x 0) (h.sublevel k))

/-- All runs, including an initially stationary run, admit a positive decrease constant. -/
theorem exists_uniform_decrease (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : (1 / 2 : ℝ) ≤ ratio)
    (hc : 0 < c) (hc1 : c < 1) {b : ℝ} (hb : ∀ z, b ≤ f z) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ k, κ * ‖g (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  rcases (hb (x 0)).eq_or_lt with hgap | hgap
  · have hzero := hf.eq_zero_of_eq_lower_bound hLip hL hb (x 0) hgap.symm
    refine ⟨1, zero_lt_one, fun k => ?_⟩
    have hx (j : ℕ) : x j = x 0 := by simpa using h.stationary_tail hzero j
    simp [hx, hzero]
  · refine ⟨_, armijoConstant_pos hL hc hc1 ha (Real.sqrt_pos.mpr (by positivity)),
      h.paper_decrease hf hLip hL ha hr hb hgap⟩

/-- Theorem 7.5's summability, vanishing gradients, finite value limit and stationary subsequences.
Only the final bounded-subsequence existence assertion needs finite dimensionality. -/
theorem global_convergence (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : (1 / 2 : ℝ) ≤ ratio)
    (hc : 0 < c) (hc1 : c < 1) (hbdd : BddBelow (Set.range f)) :
    Summable (fun k => ‖g (x k)‖ ^ 2) ∧
    Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0) ∧
    (∃ v : ℝ, Tendsto (f ∘ x) atTop (𝓝 v)) ∧
    (∀ (z : E) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 z) → g z = 0) := by
  have hb : ∀ z, sInf (Set.range f) ≤ f z := fun z => csInf_le hbdd ⟨z, rfl⟩
  obtain ⟨κ, hκ, hdec⟩ := h.exists_uniform_decrease hf hLip hL ha hr hc hc1 hb
  have hs := summable_sq_of_decrease hκ (fun k => hb (x k)) hdec
  have hz := tendsto_norm_zero_of_summable_sq hs
  refine ⟨hs, hz, ⟨⨅ k, f (x k), tendsto_atTop_ciInf h.antitone ?_⟩,
    fun z φ hφ hx => stationary_of_subsequence hLip.continuous hz hφ hx⟩
  exact ⟨sInf (Set.range f), fun y ⟨k, hk⟩ => hk ▸ hb (x k)⟩

/-- Finite-dimensional bounded runs have a stationary cluster point. -/
theorem exists_stationary_cluster [FiniteDimensional ℝ E]
    (h : NormalizedArmijoRun f g x d initial ratio c lower T)
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : (1 / 2 : ℝ) ≤ ratio)
    (hc : 0 < c) (hc1 : c < 1) (hbdd : BddBelow (Set.range f))
    (hx : Bornology.IsBounded (Set.range x)) :
    ∃ (z : E) (φ : ℕ → ℕ), g z = 0 ∧ StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) := by
  obtain ⟨z, _, φ, hφ, hz⟩ := hx.isCompact_closure.tendsto_subseq
    (fun k => subset_closure (Set.mem_range_self k))
  exact ⟨z, φ, (h.global_convergence hf hLip hL ha hr hc hc1 hbdd).2.2.2 z φ hφ hz,
    hφ, hz⟩

end NormalizedArmijoRun

/-- Construct a run from pointwise direction and initial-trial policies.
This proves the run interface is inhabited without assuming step existence. -/
theorem exists_normalizedArmijoRun
    {L : NNReal} (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (ha : 0 < lower) (hr : 0 < ratio) (hr1 : ratio < 1)
    (hc : 0 < c) (hc1 : c < 1) (direction : E → E) (trial : E → ℝ)
    (hnorm : ∀ z, g z ≠ 0 → inner (𝕜 := ℝ) (g z) (direction z) = -‖g z‖)
    (hdir : ∀ z, g z ≠ 0 → ‖direction z‖ ^ 2 ≤ 1 + T ^ 2)
    (htrial : ∀ z, lower ≤ trial z) (x0 : E) :
    ∃ x : ℕ → E, x 0 = x0 ∧
      NormalizedArmijoRun f g x (direction ∘ x) (trial ∘ x) ratio c lower T := by
  classical
  have good (z : E) (hz : g z ≠ 0) :
      ∃ m, FirstArmijoIndex f g z (direction z) (trial z) ratio c m := by
    apply exists_firstArmijoIndex_of_smooth hf hLip hL
      (show IsDescentDirection g z (direction z) from ?_)
      (ha.trans_le (htrial z)) hr hr1 hc hc1
    change inner (𝕜 := ℝ) (g z) (direction z) < 0
    rw [hnorm z hz]
    exact neg_neg_of_pos (norm_pos_iff.mpr hz)
  let next (z : E) := if hz : g z = 0 then z else
    z + backtrackingStep (trial z) ratio (Nat.find (good z hz)) • direction z
  let x (k : ℕ) := next^[k] x0
  have succ (k : ℕ) : x (k + 1) = next (x k) := Function.iterate_succ_apply' _ _ _
  refine ⟨x, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [succ]
    simp [next, hk]
  · intro k hk
    refine ⟨Nat.find (good (x k) hk), Nat.find_spec (good (x k) hk), ?_⟩
    rw [succ]
    simp [next, hk]
  · exact fun k hk => hnorm (x k) hk
  · exact fun k hk => hdir (x k) hk
  · exact fun k => htrial (x k)

end YAND
