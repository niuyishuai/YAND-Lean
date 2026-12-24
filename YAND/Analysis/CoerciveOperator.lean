import YAND.Analysis.HessianOperator

open scoped InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coercive_operator_norm_lower (A : E →L[ℝ] E) {m : ℝ}
    (hA : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (u : E) :
    m * ‖u‖ ≤ ‖A u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · have hp := norm_pos_iff.mpr hu
    have hh := hA u
    have hc := real_inner_le_norm (A u) u
    nlinarith

theorem coercive_inverse_norm_apply_le (Q : E ≃L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ) (v : E) :
    ‖Q.symm v‖ ≤ m⁻¹ * ‖v‖ := by
  have hh := coercive_operator_norm_lower Q.toContinuousLinearMap hQ (Q.symm v)
  change m * ‖Q.symm v‖ ≤ ‖Q (Q.symm v)‖ at hh
  rw [Q.apply_symm_apply] at hh
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hm).2 (by nlinarith)

theorem coercive_inverse_opNorm_le (Q : E ≃L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ) :
    ‖Q.symm.toContinuousLinearMap‖ ≤ m⁻¹ := by
  apply Q.symm.toContinuousLinearMap.opNorm_le_bound (inv_nonneg.mpr hm.le)
  exact coercive_inverse_norm_apply_le Q hm hQ

theorem coercive_inverse_quadratic_bound (Q : E ≃L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ) (g : E) :
    ⟪g, Q.symm g⟫_ℝ ≤ m⁻¹ * ‖g‖ ^ 2 := by
  calc
    _ ≤ ‖g‖ * ‖Q.symm g‖ := real_inner_le_norm _ _
    _ ≤ ‖g‖ * (m⁻¹ * ‖g‖) := mul_le_mul_of_nonneg_left
      (coercive_inverse_norm_apply_le Q hm hQ g) (norm_nonneg _)
    _ = _ := by ring

end YAND

