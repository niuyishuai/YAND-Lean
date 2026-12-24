import YAND.Analysis.HessianOperator
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter InnerProductSpace
open scoped InnerProductSpace ContDiff Topology
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In finite dimensions strict positivity supplies a uniform coercivity constant. -/
theorem positive_operator_exists_coercive (A : E →L[ℝ] E)
    (hA : ∀ u : E, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) :
    ∃ m > 0, ∀ u : E, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ := by
  have hc : Continuous (fun u : E => ⟪A u, u⟫_ℝ) := A.continuous.inner continuous_id
  obtain ⟨m, hm, hbound⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    hc.continuousOn (a := (0 : ℝ)) (by
      intro u hu
      apply hA u
      have hn : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
      intro hu0
      simp [hu0] at hn)
  refine ⟨m, hm, ?_⟩
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hn]
  have hb := hbound _ hunit
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hb
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖u‖)
  calc
    m * ‖u‖ ^ 2 = ‖u‖ ^ 2 * m := by ring
    _ ≤ ‖u‖ ^ 2 * (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪A u, u⟫_ℝ)) := hh
    _ = _ := by field_simp

omit [FiniteDimensional ℝ E] in
theorem coercive_operator_perturbation (A B : E →L[ℝ] E) {m : ℝ}
    (hA : ∀ u : E, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hclose : ‖B - A‖ ≤ m / 2) :
    ∀ u : E, (m / 2) * ‖u‖ ^ 2 ≤ ⟪B u, u⟫_ℝ := by
  intro u
  have hb : |⟪(B - A) u, u⟫_ℝ| ≤ (m / 2) * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖(B - A) u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B - A‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right ((B - A).le_opNorm u) (norm_nonneg _)
      _ = ‖B - A‖ * ‖u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hclose (sq_nonneg _)
  have hl := (abs_le.mp hb).1
  change -(m / 2 * ‖u‖ ^ 2) ≤ ⟪B u - A u, u⟫_ℝ at hl
  rw [inner_sub_left] at hl
  linarith [hA u]

/-- The local constants in Assumption 7.14 follow from its original regularity and positivity. -/
theorem exists_local_hessian_bounds {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 3 f z)
    (hpos : ∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) :
    ∃ r m M B : ℝ, 0 < r ∧ 0 < m ∧ 0 < M ∧ 0 < B ∧
      ∀ x ∈ Metric.ball z r, ContDiffAt ℝ 3 f x ∧
        (∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) ∧
        ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B := by
  obtain ⟨m, hm, hco⟩ := positive_operator_exists_coercive (hessianOperator f z)
    (by simpa only [hessianOperator_inner] using hpos)
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) z := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) z := h1.fderiv_right (by norm_num)
  have h3 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) z := h2.fderiv_right (by norm_num)
  let M := ‖fderiv ℝ (fderiv ℝ f) z‖ + 1
  let B := ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ + 1
  have hM : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ (fderiv ℝ f) x‖ < M :=
    h2.continuousAt.norm.eventually_lt_const (by dsimp [M]; linarith)
  have hB : ∀ᶠ x in 𝓝 z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ < B :=
    h3.continuousAt.norm.eventually_lt_const (by dsimp [B]; linarith)
  have hclose : ∀ᶠ x in 𝓝 z, ‖hessianOperator f x - hessianOperator f z‖ < m / 2 :=
    ((hessianOperator_contDiffAt hf).continuousAt.sub_const _).norm.eventually_lt_const
      (by simpa using half_pos hm)
  have he : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 3 f x ∧
      ‖hessianOperator f x - hessianOperator f z‖ < m / 2 ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ < M ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ < B :=
    (hf.eventually (by norm_num)).and (hclose.and (hM.and hB))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, m / 2, M, B, hr, half_pos hm, ?_, ?_, ?_⟩
  · dsimp [M]; positivity
  · dsimp [B]; positivity
  · intro x hx
    obtain ⟨hfx, hcx, hMx, hBx⟩ := hball hx
    refine ⟨hfx, ?_, hMx.le, hBx.le⟩
    simpa only [hessianOperator_inner] using
      coercive_operator_perturbation (hessianOperator f z) (hessianOperator f x) hco hcx.le

end YAND
