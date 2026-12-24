import YAND.Convergence.PL
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Module

/-! Strong convexity and the bridges needed by Theorem 7.6.
Uses fixed Mathlib definitions and one-dimensional convex derivative bounds.
No external implementation is imported or copied. -/

namespace YAND
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {μ : ℝ}

/-- The first-order lower bound obtained by restricting convexity to a line. -/
theorem convex_first_order (hc : ConvexOn ℝ Set.univ f) {x : E}
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) (y : E) :
    f x + f' (y - x) ≤ f y := by
  let p : ℝ → E := fun t => x + t • (y - x)
  have hp : HasDerivAt p (y - x) 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hc' : ConvexOn ℝ Set.univ (f ∘ p) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ u v hu hv huv
    have hid : p (u • a + v • b) = u • p a + v • p b := by
      obtain rfl : v = 1 - u := by linarith
      dsimp [p]
      module
    rw [Function.comp_apply, hid]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
  have hd : HasDerivAt (f ∘ p) (f' (y - x)) 0 := by
    have hf' : HasFDerivAt f f' (p 0) := by simpa [p] using hf
    exact hf'.comp_hasDerivAt 0 hp
  have hs := hc'.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num) hd
  simp [slope, p] at hs
  rw [map_sub]
  linarith

/-- Quadratic lower support from the standard Mathlib strong-convexity definition. -/
theorem HasGradientFieldOn.strong_convex_lower
    (hf : HasGradientFieldOn f g Set.univ) (hc : StrongConvexOn Set.univ μ f)
    (x y : E) :
    f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hd := (hf x (Set.mem_univ x)).sub
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (μ / 2))
  have h := convex_first_order (strongConvexOn_iff_convex.mp hc) hd y
  simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul] at h
  rw [norm_sub_sq_real, real_inner_comm x y]
  simp only [inner_sub_right, real_inner_self_eq_norm_sq, two_smul] at h ⊢
  nlinarith

/-- Strong convexity implies the PL bound relative to any attained function value. -/
theorem HasGradientFieldOn.strong_convex_pl
    (hf : HasGradientFieldOn f g Set.univ) (hc : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) (z : E) : HasPL f g (f z) μ := by
  intro x
  have h := hf.strong_convex_lower hc x z
  have hi : - (‖g x‖ * ‖z - x‖) ≤ ⟪g x, z - x⟫ :=
    (abs_le.mp (abs_real_inner_le_norm (g x) (z - x))).1
  have hm := mul_nonneg hμ.le (show 0 ≤ f z - f x +
      ‖g x‖ * ‖z - x‖ - μ / 2 * ‖z - x‖ ^ 2 by linarith)
  nlinarith [sq_nonneg (μ * ‖z - x‖ - ‖g x‖)]

/-- A global minimizer of the differentiable objective has zero gradient. -/
theorem HasGradientFieldOn.zero_at_min
    (hf : HasGradientFieldOn f g Set.univ) {z : E} (hz : ∀ y, f z ≤ f y) :
    g z = 0 := by
  have hm : IsLocalMin f z := Filter.Eventually.of_forall hz
  have hd := hm.hasFDerivAt_eq_zero (hf z (Set.mem_univ z))
  have hi := congrArg (fun l : E →L[ℝ] ℝ => l (g z)) hd
  simpa [real_inner_self_eq_norm_sq] using hi

/-- Quadratic growth about a stationary point. -/
theorem HasGradientFieldOn.strong_convex_gap
    (hf : HasGradientFieldOn f g Set.univ) (hc : StrongConvexOn Set.univ μ f)
    {z : E} (hz : g z = 0) (x : E) :
    μ / 2 * ‖x - z‖ ^ 2 ≤ f x - f z := by
  have h := hf.strong_convex_lower hc z x
  simp only [hz, inner_zero_left, add_zero] at h
  linarith

/-- Equality with the minimum value identifies the unique minimizer. -/
theorem HasGradientFieldOn.strong_convex_eq_min
    (hf : HasGradientFieldOn f g Set.univ) (hc : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {z x : E} (hz : ∀ y, f z ≤ f y) (hx : f x = f z) : x = z := by
  have h := hf.strong_convex_gap hc (hf.zero_at_min hz) x
  rw [hx, sub_self] at h
  have hn : ‖x - z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x - z‖]
  exact sub_eq_zero.mp (by simpa using hn)

/-- The sublevel set at the origin lies in an explicit bounded ball. -/
theorem HasGradientFieldOn.strong_convex_sublevel_bound
    (hf : HasGradientFieldOn f g Set.univ) (hc : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) {y : E} (hy : f y ≤ f 0) :
    ‖y‖ ≤ 2 * ‖g 0‖ / μ := by
  have h := hf.strong_convex_lower hc 0 y
  simp only [sub_zero] at h
  have hi := (abs_le.mp (abs_real_inner_le_norm (g 0) y)).1
  apply (le_div_iff₀ hμ).mpr
  by_contra hn
  have hp : 0 < ‖y‖ := by
    by_contra hn'; have he : ‖y‖ = 0 := le_antisymm (le_of_not_gt hn') (norm_nonneg y)
    apply hn
    rw [he, zero_mul]
    positivity
  have hm := mul_pos (show 0 < ‖y‖ * μ - 2 * ‖g 0‖ by linarith) hp
  nlinarith

/-- Finite-dimensional compactness attains the unique strongly convex minimum. -/
theorem HasGradientFieldOn.exists_unique_min [FiniteDimensional ℝ E]
    (hf : HasGradientFieldOn f g Set.univ) (hc : StrongConvexOn Set.univ μ f)
    (hμ : 0 < μ) : ∃! z, ∀ y, f z ≤ f y := by
  let R := 2 * ‖g 0‖ / μ
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hzero : (0 : E) ∈ Metric.closedBall 0 R := by simpa
  have hcont : Continuous f := continuous_iff_continuousAt.mpr
    (fun y => (hf y (Set.mem_univ y)).continuousAt)
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, hzero⟩ hcont.continuousOn
  have hm : ∀ y, f z ≤ f y := by
    intro y
    by_cases hy : f y ≤ f 0
    · apply hmin
      simpa using hf.strong_convex_sublevel_bound hc hμ hy
    · exact (hmin hzero).trans (le_of_not_ge hy)
  refine ⟨z, hm, ?_⟩
  intro w hw
  exact hf.strong_convex_eq_min hc hμ hm (le_antisymm (hw z) (hm w))

omit [InnerProductSpace ℝ E] in
/-- A geometric squared-norm bound gives an explicit R-linear norm bound. -/
theorem norm_le_sqrt_geometric {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    {v : E} {k : ℕ} (h : ‖v‖ ^ 2 ≤ C * r ^ k) :
    ‖v‖ ≤ Real.sqrt C * (Real.sqrt r) ^ k := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖v‖ ^ 2 ≤ C * r ^ k := h
    _ = (Real.sqrt C * Real.sqrt r ^ k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, Nat.mul_comm k 2, pow_mul, Real.sq_sqrt hr]

open Filter
open scoped Topology

omit [InnerProductSpace ℝ E] in
/-- A geometric squared-norm bound forces the norm to tend to zero. -/
theorem norm_tendsto_zero_of_sq_le_geometric {C r : ℝ} (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr1 : r < 1) {v : ℕ → E} (h : ∀ k, ‖v k‖ ^ 2 ≤ C * r ^ k) :
    Tendsto (fun k => ‖v k‖) atTop (𝓝 0) := by
  have hq : Real.sqrt r < 1 := by
    simpa using Real.sqrt_lt_sqrt hr hr1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg r) hq).const_mul
    (Real.sqrt C)
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => norm_le_sqrt_geometric hC hr (h k))
    (by simpa using ht)

end YAND
