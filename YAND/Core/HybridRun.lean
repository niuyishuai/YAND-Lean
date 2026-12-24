import YAND.AffineGeometry.ScaledDirection
import YAND.Convergence.Armijo
import Mathlib.Logic.Function.Iterate

open Module
open scoped InnerProductSpace
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exact unit-first test, using the actual Hessian inverse and actual scaled direction. -/
def UnitAffineAccepted (f : E → ℝ) (hdim : finrank ℝ E = Fintype.card ι + 1)
    (c : ℝ) (x : E) : Prop :=
  f (x + scaledAffineDirection f hdim x) ≤ f x -
    c * ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ

/-- The policy records only updates, including constant continuation at exact stationarity. -/
structure HybridArmijoRun (f : E → ℝ) (hdim : finrank ℝ E = Fintype.card ι + 1)
    (initial ratio c : ℝ) (x : ℕ → E) : Prop where
  stopped : ∀ k, gradient f (x k) = 0 → x (k + 1) = x k
  unit : ∀ k, UnitAffineAccepted f hdim c (x k) →
    x (k + 1) = x k + scaledAffineDirection f hdim (x k)
  fallback : ∀ k (hg : gradient f (x k) ≠ 0), ¬ UnitAffineAccepted f hdim c (x k) →
    ∃ m, FirstArmijoIndex f (gradient f) (x k)
      (analyticAffineDirection f (x k) (gradient f (x k)) hdim hg) initial ratio c m ∧
      x (k + 1) = x k + backtrackingStep initial ratio m •
        analyticAffineDirection f (x k) (gradient f (x k)) hdim hg

theorem exists_hybridArmijoRun {f : E → ℝ}
    (hdim : finrank ℝ E = Fintype.card ι + 1) {L : NNReal} {initial ratio c : ℝ}
    (hf : HasGradientFieldOn f (gradient f) Set.univ) (hLip : LipschitzWith L (gradient f))
    (hL : 0 < (L : ℝ)) (hi : 0 < initial) (hr : 0 < ratio) (hr1 : ratio < 1)
    (hc : 0 < c) (hc1 : c < 1) (x0 : E) :
    ∃ x : ℕ → E, x 0 = x0 ∧ HybridArmijoRun f hdim initial ratio c x := by
  classical
  have good (z : E) (hg : gradient f z ≠ 0) :
      ∃ m, FirstArmijoIndex f (gradient f) z
        (analyticAffineDirection f z (gradient f z) hdim hg) initial ratio c m := by
    apply exists_firstArmijoIndex_of_smooth hf hLip hL _ hi hr hr1 hc hc1
    change ⟪gradient f z, analyticAffineDirection f z (gradient f z) hdim hg⟫_ℝ < 0
    rw [analyticAffineDirection_inner]
    exact neg_neg_of_pos (norm_pos_iff.mpr hg)
  let next (z : E) := if hg : gradient f z = 0 then z else
    if UnitAffineAccepted f hdim c z then z + scaledAffineDirection f hdim z else
      z + backtrackingStep initial ratio (Nat.find (good z hg)) •
        analyticAffineDirection f z (gradient f z) hdim hg
  let x (k : ℕ) := next^[k] x0
  have hs (k : ℕ) : x (k + 1) = next (x k) := Function.iterate_succ_apply' _ _ _
  refine ⟨x, rfl, ?_, ?_, ?_⟩
  · intro k hk
    rw [hs]
    simp [next, hk]
  · intro k hk
    rw [hs]
    by_cases hg : gradient f (x k) = 0
    · simp [next, hg, scaledAffineDirection_of_stationary f hdim (x k) hg]
    · simp [next, hg, hk]
  · intro k hg hn
    refine ⟨Nat.find (good (x k) hg), Nat.find_spec (good (x k) hg), ?_⟩
    rw [hs]
    simp [next, hg, hn]

namespace HybridArmijoRun
variable {f : E → ℝ} {hdim : finrank ℝ E = Fintype.card ι + 1}
  {initial ratio c : ℝ} {x : ℕ → E}

theorem stationary_tail (h : HybridArmijoRun f hdim initial ratio c x)
    {k : ℕ} (hk : gradient f (x k) = 0) (j : ℕ) : x (k + j) = x k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, h.stopped (k + j) (by simpa [ih] using hk), ih]

theorem antitone (h : HybridArmijoRun f hdim initial ratio c x) (hc : 0 ≤ c)
    (ha : ∀ z, 0 ≤ ⟪gradient f z, (hessianOperator f z).inverse (gradient f z)⟫_ℝ) :
    Antitone (f ∘ x) := by
  apply antitone_nat_of_succ_le
  intro k
  change f (x (k + 1)) ≤ f (x k)
  by_cases hg : gradient f (x k) = 0
  · rw [h.stopped k hg]
  by_cases ht : UnitAffineAccepted f hdim c (x k)
  · rw [h.unit k ht]
    exact ht.trans (sub_le_self _ (mul_nonneg hc (ha (x k))))
  · obtain ⟨m, hm, hx⟩ := h.fallback k hg ht
    rw [hx]
    apply le_of_lt
    apply hm.1.strict_decrease
    change ⟪gradient f (x k), analyticAffineDirection f (x k) (gradient f (x k)) hdim hg⟫_ℝ < 0
    rw [analyticAffineDirection_inner]
    exact neg_neg_of_pos (norm_pos_iff.mpr hg)

end HybridArmijoRun
end YAND
