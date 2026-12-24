import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

noncomputable section
open Set Metric MeasureTheory
open scoped Topology

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual closed radial body swept out by segments from zero to `R θ • θ`. -/
def radialBody (R : sphere (0 : E) 1 → ℝ) : Set E :=
  Set.range (fun p : sphere (0 : E) 1 × Icc (0 : ℝ) 1 =>
    ((p.2 : ℝ) * R p.1) • (p.1 : E))

/-- A continuous radius gives an actual compact body in finite dimension. -/
theorem isCompact_radialBody [FiniteDimensional ℝ E]
    {R : sphere (0 : E) 1 → ℝ} (hR : Continuous R) : IsCompact (radialBody R) := by
  apply isCompact_range
  exact ((continuous_subtype_val.comp continuous_snd).mul
    (hR.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_fst)

/-- Positive radii have the intended membership on every positive ray. -/
theorem smul_mem_radialBody_iff {R : sphere (0 : E) 1 → ℝ}
    (hR : ∀ θ, 0 < R θ) (θ : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    r • (θ : E) ∈ radialBody R ↔ r ≤ R θ := by
  constructor
  · rintro ⟨⟨η, t⟩, heq⟩
    have hnθ : ‖(θ : E)‖ = 1 := by simp
    have hnη : ‖(η : E)‖ = 1 := by simp
    have htR : 0 ≤ (t : ℝ) * R η := mul_nonneg t.property.1 (hR η).le
    have heqr : (t : ℝ) * R η = r := by
      have := congrArg norm heq
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg htR,
        abs_of_pos hr, hnθ, hnη, mul_one] using this
    have heqθ : η = θ := by
      apply Subtype.ext
      apply smul_right_injective E hr.ne'
      simpa only [heqr] using heq
    subst η
    rw [← heqr]
    exact mul_le_of_le_one_left (hR θ).le t.property.2
  · intro hrR
    refine ⟨(θ, ⟨r / R θ, ⟨div_nonneg hr.le (hR θ).le,
      (div_le_one (hR θ)).2 hrR⟩⟩), ?_⟩
    simp only [div_mul_cancel₀ _ (hR θ).ne']

/-- Every ray contains the origin. -/
theorem zero_mem_radialBody (R : sphere (0 : E) 1 → ℝ) (θ : sphere (0 : E) 1) :
    (0 : E) ∈ radialBody R := by
  refine ⟨(θ, ⟨0, by norm_num⟩), ?_⟩
  simp

/-- A uniform positive radial lower bound gives a ball contained in the body. -/
theorem closedBall_subset_radialBody [Nontrivial E]
    {R : sphere (0 : E) 1 → ℝ} (hR : ∀ θ, 0 < R θ)
    {a : ℝ} (hRa : ∀ θ, a ≤ R θ) :
    closedBall (0 : E) a ⊆ radialBody R := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let θ : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
    exact zero_mem_radialBody R θ
  · let θ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxa : ‖x‖ ≤ a := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hm := (smul_mem_radialBody_iff hR θ hnorm).2 (hxa.trans (hRa θ))
    simpa only [θ, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] using hm

/-- A constant positive radius produces the standard closed ball. -/
theorem radialBody_const_eq_closedBall [Nontrivial E] {c : ℝ} (hc : 0 < c) :
    radialBody (fun _ : sphere (0 : E) 1 => c) = closedBall (0 : E) c := by
  apply Subset.antisymm
  · rintro x ⟨⟨θ, t⟩, rfl⟩
    have htc : 0 ≤ (t : ℝ) * c := mul_nonneg t.property.1 hc.le
    have hnθ : ‖(θ : E)‖ = 1 := by simp
    simpa only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg htc, hnθ, mul_one] using
      mul_le_of_le_one_left hc.le t.property.2
  · exact closedBall_subset_radialBody (fun _ => hc) (fun _ => le_rfl)

end YAND

