import YAND.Core.LineSearch
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
First acceptance in Armijo backtracking (Section 6 and Lemma 7.4).
The lower bound accounts for acceptance of the initial trial as well as
acceptance after one or more reductions. The results here assume that small
steps are acceptable. The smoothness argument establishing this property
appears in the convergence analysis.
-/

namespace YAND

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trial with zero-based backtracking index `m`. -/
def backtrackingStep (initial ratio : ℝ) (m : ℕ) : ℝ := ratio ^ m * initial

/-- The first accepted trial, rather than an arbitrary Armijo step. -/
def FirstArmijoIndex (f : E → ℝ) (g : E → E) (x d : E)
    (initial ratio c : ℝ) (m : ℕ) : Prop :=
  Armijo f g x d (backtrackingStep initial ratio m) c ∧
    ∀ j < m, ¬ Armijo f g x d (backtrackingStep initial ratio j) c

theorem firstArmijoIndex_zero_iff {f : E → ℝ} {g : E → E} {x d : E}
    {initial ratio c : ℝ} :
    FirstArmijoIndex f g x d initial ratio c 0 ↔ Armijo f g x d initial c := by
  simp [FirstArmijoIndex, backtrackingStep]

theorem backtrackingStep_pos {initial ratio : ℝ} (hi : 0 < initial)
    (hr : 0 < ratio) (m : ℕ) : 0 < backtrackingStep initial ratio m :=
  mul_pos (pow_pos hr m) hi

/-- A proved interval of acceptable positive steps implies finite termination. -/
theorem exists_firstArmijoIndex {f : E → ℝ} {g : E → E} {x d : E}
    {initial ratio c threshold : ℝ} (hi : 0 < initial) (hr : 0 < ratio)
    (hr1 : ratio < 1) (ht : 0 < threshold)
    (small : ∀ a, 0 < a → a ≤ threshold → Armijo f g x d a c) :
    ∃ m, FirstArmijoIndex f g x d initial ratio c m := by
  classical
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ht hi) hr1
  have good : ∃ m, Armijo f g x d (backtrackingStep initial ratio m) c := by
    refine ⟨m, small _ (backtrackingStep_pos hi hr m) ?_⟩
    exact ((lt_div_iff₀ hi).mp hm).le
  exact ⟨Nat.find good, Nat.find_spec good, fun j hj => Nat.find_min good hj⟩

/-- The bound includes the case where the initial trial is accepted. -/
theorem FirstArmijoIndex.lower_bound {f : E → ℝ} {g : E → E} {x d : E}
    {initial ratio c threshold : ℝ} {m : ℕ}
    (h : FirstArmijoIndex f g x d initial ratio c m)
    (hi : 0 < initial) (hr : 0 < ratio)
    (small : ∀ a, 0 < a → a ≤ threshold → Armijo f g x d a c) :
    min initial (ratio * threshold) ≤ backtrackingStep initial ratio m := by
  cases m with
  | zero => simp [backtrackingStep]
  | succ k =>
    have hprev : threshold < backtrackingStep initial ratio k := by
      by_contra hn
      exact h.2 k (Nat.lt_succ_self k)
        (small _ (backtrackingStep_pos hi hr k) (le_of_not_gt hn))
    have hmul := mul_lt_mul_of_pos_left hprev hr
    have hstep : backtrackingStep initial ratio (k + 1) =
        ratio * backtrackingStep initial ratio k := by
      simp only [backtrackingStep, pow_succ]
      ring
    rw [hstep]
    exact (min_le_right initial (ratio * threshold)).trans hmul.le

end YAND
