import YAND.Analysis.QuadraticTaylorRegularity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
open Filter Set Metric
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A normalized C³ quadratic part gives bounds uniform in all unit directions. -/
theorem exists_uniform_quadraticTaylorKernel_bounds {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0)
    (hH : ∀ y : E, fderiv ℝ (fderiv ℝ f) 0 y y = ‖y‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ → ∀ θ : E, ‖θ‖ = 1 →
      (1 / 3 : ℝ) < quadraticTaylorKernel f s θ ∧ quadraticTaylorKernel f s θ < 2 / 3 := by
  let W : Set (ℝ × E) :=
    {p | (1 / 3 : ℝ) < quadraticTaylorKernel f p.1 p.2 ∧
      quadraticTaylorKernel f p.1 p.2 < 2 / 3}
  have hsub : ({0} : Set ℝ) ×ˢ sphere (0 : E) 1 ⊆ interior W := by
    rintro ⟨s, θ⟩ ⟨hs, hθ⟩
    rcases hs with rfl
    have hn : ‖θ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hθ
    have he : quadraticTaylorKernel f 0 θ = (1 / 2 : ℝ) := by
      rw [quadraticTaylorKernel_zero, hH, hn]
      norm_num
    apply mem_interior_iff_mem_nhds.mpr
    exact (contDiffAt_quadraticTaylorKernel_zero hf θ).continuousAt
      (Ioo_mem_nhds (by rw [he]; norm_num) (by rw [he]; norm_num))
  obtain ⟨U, V, hU, hV, h0U, hSV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_sphere (0 : E) 1) isOpen_interior hsub
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton (0 : ℝ))))
  refine ⟨δ, hδ, ?_⟩
  intro s hs θ hθ
  have hsU : s ∈ U := hb (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hs)
  have hθV : θ ∈ V := hSV (by simpa only [mem_sphere, dist_zero_right] using hθ)
  have hmem : (s, θ) ∈ W := interior_subset (hUV ⟨hsU, hθV⟩)
  exact hmem

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual local sublevel control follows from the uniform kernel and Taylor factorization. -/
theorem exists_local_normalized_quadratic_bounds {f : E → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (h0 : f 0 = 0) (hD : fderiv ℝ f 0 = 0)
    (hH : ∀ y : E, fderiv ℝ (fderiv ℝ f) 0 y y = ‖y‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : E, ‖u‖ < δ →
      (1 / 3 : ℝ) * ‖u‖ ^ 2 ≤ f u ∧ f u ≤ (2 / 3 : ℝ) * ‖u‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, hQ⟩ := exists_uniform_quadraticTaylorKernel_bounds hf hH
  obtain ⟨δ₂, hδ₂, hlocal⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by norm_num))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro u hu
  by_cases hzero : u = 0
  · subst u
    simp [h0]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
  have hunit : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hsδ : |‖u‖| < δ₁ := by
    rw [abs_of_nonneg (norm_nonneg u)]
    exact lt_of_lt_of_le hu (min_le_left δ₁ δ₂)
  have hq := hQ ‖u‖ hsδ (‖u‖⁻¹ • u) hunit
  have ht : f u = ‖u‖ ^ 2 * quadraticTaylorKernel f ‖u‖ (‖u‖⁻¹ • u) := by
    have hfseg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (t • (‖u‖ • (‖u‖⁻¹ • u))) := by
      intro t ht
      rw [smul_inv_smul₀ hn]
      apply (hlocal ?_).of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
      rw [dist_zero_right]
      calc
        ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
        _ = ‖u‖ := one_mul _
        _ < δ₂ := lt_of_lt_of_le hu (min_le_right δ₁ δ₂)
    simpa only [smul_inv_smul₀ hn] using
      quadraticTaylorKernel_factorization ‖u‖ (‖u‖⁻¹ • u) hfseg h0 hD
  have hlo := mul_le_mul_of_nonneg_left hq.1.le (sq_nonneg ‖u‖)
  have hhi := mul_le_mul_of_nonneg_left hq.2.le (sq_nonneg ‖u‖)
  rw [← ht] at hlo hhi
  constructor <;> nlinarith

end YAND
