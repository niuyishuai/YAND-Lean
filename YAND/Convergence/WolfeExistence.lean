import YAND.Convergence.Armijo
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

open Filter
open scoped Topology
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_strongWolfe_of_smooth {f : E → ℝ} {g : E → E} {L : NNReal}
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hbdd : BddBelow (Set.range f)) {x d : E}
    (hd : IsDescentDirection g x d) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (h₁₂ : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ a, StrongWolfe f g x d a c₁ c₂ := by
  have hc : c₁ < 1 := h₁₂.trans hc₂
  let c' := (c₁ + 1) / 2
  have hcc : c₁ < c' := by dsimp [c']; linarith
  have hc' : c' < 1 := by dsimp [c']; linarith
  obtain ⟨m, hm⟩ := exists_firstArmijoIndex_of_smooth hf hLip hL hd
    (initial := 1) (ratio := 1/2) (c := c') zero_lt_one (by norm_num)
    (by norm_num) (hc₁.trans hcc) hc'
  let t := backtrackingStep 1 (1/2) m
  have ht : 0 < t := hm.1.1
  let s := inner (𝕜 := ℝ) (g x) d
  have hs : s < 0 := hd
  let ψ (a : ℝ) := f (x + a • d) - c₁ * a * s
  have hψ0 : ψ 0 = f x := by simp [ψ]
  have hsmall : ψ t < ψ 0 := by
    have hcct : c₁ * t * s > c' * t * s := by nlinarith [mul_neg_of_pos_of_neg ht hs]
    have hstep := hm.1.2.2.2
    change f (x + t • d) ≤ f x + c' * t * s at hstep
    dsimp [ψ]
    simp only [zero_smul, add_zero, mul_zero, zero_mul, sub_zero]
    linarith
  obtain ⟨b, hb⟩ := hbdd
  have hlow : ∀ y, b ≤ f y := fun y => hb ⟨y, rfl⟩
  have hp : 0 < -c₁ * s := mul_pos_of_neg_of_neg (neg_neg_of_pos hc₁) hs
  obtain ⟨R, hR⟩ := exists_gt (max t ((f x - b) / (-c₁ * s)))
  have htR : t < R := (le_max_left _ _).trans_lt hR
  have hR0 : 0 < R := ht.trans htR
  have hlarge : ψ 0 < ψ R := by
    have hh := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hR)
    rw [hψ0]
    dsimp [ψ]
    nlinarith [hlow (x + R • d)]
  have hder (a : ℝ) : HasDerivAt ψ
      (inner (𝕜 := ℝ) (g (x + a • d)) d - c₁ * s) a := by
    have hline : HasDerivAt (fun t : ℝ => x + t • d) d a := by
      simpa using ((hasDerivAt_id a).smul_const d).const_add x
    have hcomp : HasDerivAt (fun t : ℝ => f (x + t • d))
        (inner (𝕜 := ℝ) (g (x + a • d)) d) a := by
      have hraw := (hf (x + a • d) (Set.mem_univ _)).comp_hasDerivAt a hline
      convert hraw using 1 <;> rfl
    have hlinear : HasDerivAt (fun a : ℝ => c₁ * a * s) (c₁ * s) a := by
      simpa using ((hasDerivAt_id a).const_mul c₁).mul_const s
    exact hcomp.sub hlinear
  have hcont : Continuous ψ := continuous_iff_continuousAt.mpr (fun a => (hder a).continuousAt)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hR0.le) hcont.continuousOn
  have htmem : t ∈ Set.Icc (0 : ℝ) R := ⟨ht.le, htR.le⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) R := ⟨le_rfl, hR0.le⟩
  have ha0 : 0 < a := by
    rcases ha.1.eq_or_lt with he | he
    · have hh := hmin htmem
      rw [← he] at hh
      exact False.elim ((not_lt_of_ge hh) hsmall)
    · exact he
  have haR : a < R := by
    rcases ha.2.lt_or_eq with he | he
    · exact he
    · have hh := hmin h0mem
      rw [he] at hh
      exact False.elim ((not_lt_of_ge hh) hlarge)
  have hzero := (hmin.isLocalMin (Icc_mem_nhds ha0 haR)).hasDerivAt_eq_zero (hder a)
  have hdereq : inner (𝕜 := ℝ) (g (x + a • d)) d = c₁ * s := sub_eq_zero.mp hzero
  refine ⟨a, ⟨ha0, hc₁, hc, ?_⟩, h₁₂, hc₂, ?_⟩
  · have hh := hmin h0mem
    change ψ a ≤ ψ 0 at hh
    rw [hψ0] at hh
    dsimp [ψ, s] at hh
    linarith
  · rw [hdereq, abs_mul, abs_of_pos hc₁]
    exact mul_le_mul_of_nonneg_right h₁₂.le (abs_nonneg s)

/-- A pointwise descent policy admits an actual strong-Wolfe run. -/
theorem exists_strongWolfeRun {f : E → ℝ} {g : E → E} {L : NNReal}
    (hf : HasGradientFieldOn f g Set.univ) (hLip : LipschitzWith L g)
    (hL : 0 < (L : ℝ)) (hbdd : BddBelow (Set.range f)) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (h₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (direction : E → E) (hd : ∀ z, g z ≠ 0 → IsDescentDirection g z (direction z)) (x0 : E) :
    ∃ x : ℕ → E, x 0 = x0 ∧
      (∀ k, g (x k) = 0 → x (k+1) = x k) ∧
      (∀ k, g (x k) ≠ 0 → ∃ a, StrongWolfe f g (x k) (direction (x k)) a c₁ c₂ ∧
        x (k+1) = x k + a • direction (x k)) := by
  classical
  have good (z : E) (hz : g z ≠ 0) : ∃ a, StrongWolfe f g z (direction z) a c₁ c₂ :=
    exists_strongWolfe_of_smooth hf hLip hL hbdd (hd z hz) hc₁ h₁₂ hc₂
  let next (z : E) := if hz : g z = 0 then z else z + (good z hz).choose • direction z
  let x (k : ℕ) := next^[k] x0
  have succ (k : ℕ) : x (k+1) = next (x k) := Function.iterate_succ_apply' _ _ _
  refine ⟨x, rfl, ?_, ?_⟩
  · intro k hk
    rw [succ]
    simp [next, hk]
  · intro k hk
    refine ⟨(good (x k) hk).choose, (good (x k) hk).choose_spec, ?_⟩
    rw [succ]
    simp [next, hk]

end YAND
