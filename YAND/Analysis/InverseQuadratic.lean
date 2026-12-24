import YAND.Analysis.ConvexHessian
import YAND.AffineGeometry.ScaledDirection

open Set Module InnerProductSpace
open scoped ContDiff InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem positive_inverse_quadratic_lower (Q : E ≃L[ℝ] E) {L : ℝ}
    (hs : Q.toContinuousLinearMap.toLinearMap.IsSymmetric)
    (hp : ∀ u, 0 ≤ ⟪Q u, u⟫_ℝ) (hL : 0 < L)
    (hu : ∀ u, ⟪Q u, u⟫_ℝ ≤ L * ‖u‖ ^ 2) (g : E) :
    ‖g‖ ^ 2 / L ≤ ⟪g, Q.symm g⟫_ℝ := by
  have h := hp (L • Q.symm g - g)
  have hc : ⟪Q g, Q.symm g⟫_ℝ = ‖g‖ ^ 2 := by
    change ⟪Q.toContinuousLinearMap.toLinearMap g, Q.symm g⟫_ℝ = _
    rw [hs]
    change ⟪g, Q (Q.symm g)⟫_ℝ = _
    rw [Q.apply_symm_apply, real_inner_self_eq_norm_sq]
  simp only [map_sub, map_smul, Q.apply_symm_apply, inner_sub_left,
    inner_sub_right, real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hc] at h
  apply (div_le_iff₀ hL).mpr
  have hq := hu g
  nlinarith

theorem coercive_le_operator_norm [Nontrivial E] (A : E →L[ℝ] E) {mu : ℝ}
    (hc : ∀ u, mu * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) : mu ≤ ‖A‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hn := norm_pos_iff.mpr hu
  have h := (coercive_operator_norm_lower A hc u).trans (A.le_opNorm u)
  nlinarith

variable [FiniteDimensional ℝ E]

theorem strongConvex_smooth_constants [Nontrivial E] {f : E → ℝ} {mu : ℝ} {L : NNReal}
    (hf : ∀ x, ContDiffAt ℝ 2 f x) (hc : StrongConvexOn univ mu f)
    (hL : LipschitzWith L (gradient f)) : mu ≤ (L : ℝ) := by
  have hlo : mu ≤ ‖hessianOperator f 0‖ := coercive_le_operator_norm _ (by
    intro u
    rw [hessianOperator_inner]
    exact strongConvex_hessian_lower hf hc 0 u)
  rw [hessianOperator_norm] at hlo
  exact hlo.trans (smooth_hessian_norm_le (hf 0) hL)

theorem strongConvex_newton_decrement_lower {f : E → ℝ} {mu : ℝ} {L : NNReal}
    (hf : ∀ x, ContDiffAt ℝ 2 f x) (hc : StrongConvexOn univ mu f) (hm : 0 < mu)
    (hL : LipschitzWith L (gradient f)) (hL0 : 0 < (L : ℝ)) (x : E) :
    ‖gradient f x‖ ^ 2 / L ≤
      ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ := by
  have hco : ∀ u, mu * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫_ℝ := by
    intro u
    rw [hessianOperator_inner]
    exact strongConvex_hessian_lower hf hc x u
  let Q := positiveOperatorEquiv (hessianOperator f x) (coercive_operator_strict _ hm hco)
  have hQ : Q.toContinuousLinearMap = hessianOperator f x := rfl
  have hM : ‖hessianOperator f x‖ ≤ (L : ℝ) := by
    rw [hessianOperator_norm]
    exact smooth_hessian_norm_le (hf x) hL
  have hs : Q.toContinuousLinearMap.toLinearMap.IsSymmetric := by
    rw [hQ]
    exact hessianOperator_symmetric (hf x)
  have hp : ∀ u, 0 ≤ ⟪Q u, u⟫_ℝ := fun u =>
    (mul_nonneg hm.le (sq_nonneg ‖u‖)).trans (hco u)
  have hu : ∀ u, ⟪Q u, u⟫_ℝ ≤ (L : ℝ) * ‖u‖ ^ 2 := by
    intro u
    calc
      _ ≤ ‖hessianOperator f x u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖hessianOperator f x‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right ((hessianOperator f x).le_opNorm u) (norm_nonneg _)
      _ ≤ (L * ‖u‖) * ‖u‖ := by gcongr
      _ = _ := by ring
  rw [← hQ, ContinuousLinearMap.inverse_equiv]
  exact positive_inverse_quadratic_lower Q hs hp hL0 hu (gradient f x)

end YAND
