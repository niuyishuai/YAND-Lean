import YAND.AffineGeometry.QuadraticNormal
import YAND.AffineGeometry.TangentAnalyticVector

open Module Submodule InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem coercive_inverse_inner_pos (Q : E ≃L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (hQ : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ) {g : E} (hg : g ≠ 0) :
    0 < ⟪g, Q.symm g⟫_ℝ := by
  have hn : Q.symm g ≠ 0 := by
    intro h
    exact hg (Q.symm.injective (by simpa using h))
  have hp := (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le (hQ (Q.symm g))
  simpa using hp

/-- The normalized Newton vector has the same mixed-Hessian tangent part as the analytic formula. -/
theorem normalizedNewton_tangentExpression (f : E → ℝ) (x g : E) (hg : g ≠ 0)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x)
    (P : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hP : P.toContinuousLinearMap = tangentHessianOperator f x g)
    (ha : ⟪g, Q.symm g⟫_ℝ ≠ 0) :
    (‖g‖ / ⟪g, Q.symm g⟫_ℝ) • (-Q.symm g) =
      (P.symm (tangentMixedVector f x g)).val - ‖g‖⁻¹ • g := by
  let d := (‖g‖ / ⟪g, Q.symm g⟫_ℝ) • (-Q.symm g)
  have hgd : ⟪g, d⟫_ℝ = -‖g‖ := by
    simp only [d, inner_smul_right, inner_neg_right]
    field_simp
  have hgn : ⟪g, ‖g‖⁻¹ • g⟫_ℝ = ‖g‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  let z : gradientTangentSpace g := ⟨d + ‖g‖⁻¹ • g, by
    rw [mem_orthogonal_singleton_iff_inner_right, inner_add_right, hgd, hgn]
    ring⟩
  have hHd : hessianOperator f x d = (-(‖g‖ / ⟪g, Q.symm g⟫_ℝ)) • g := by
    rw [← hQ]
    change Q d = _
    simp [d]
  have hpz : P z = tangentMixedVector f x g := by
    change P.toContinuousLinearMap z = _
    rw [hP]
    change (gradientTangentSpace g).orthogonalProjectionOnto
      (hessianOperator f x (d + ‖g‖⁻¹ • g)) = tangentMixedVector f x g
    rw [map_add, hHd, map_add, map_smul,
      orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
    simp [tangentMixedVector]
  have hz : z = P.symm (tangentMixedVector f x g) := by
    rw [← hpz, P.symm_apply_apply]
  have hc := congrArg Subtype.val hz
  change d + ‖g‖⁻¹ • g = _ at hc
  exact eq_sub_iff_add_eq.mpr hc

end YAND
