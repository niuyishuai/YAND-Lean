import YAND.AffineGeometry.ScaledNewtonBound

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem newtonDirection_hessian (f : E → ℝ) (x : E)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x) :
    hessianOperator f x (newtonDirection f x) = -gradient f x := by
  rw [newtonDirection_eq f x Q hQ, map_neg]
  rw [← hQ]
  change -(Q (Q.symm (gradient f x))) = _
  rw [Q.apply_symm_apply]

theorem newtonDirection_energy (f : E → ℝ) (x : E)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x) :
    ⟪hessianOperator f x (newtonDirection f x), newtonDirection f x⟫_ℝ =
      ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ := by
  rw [newtonDirection_hessian f x Q hQ, newtonDirection, inner_neg_neg]

/-- The cubic correction is tangent to the gradient, so its cross energy vanishes exactly. -/
theorem scaledAffineDirection_energy (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hf : ContDiffAt ℝ 2 f x)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x) :
    ⟪hessianOperator f x (scaledAffineDirection f hdim x), scaledAffineDirection f hdim x⟫_ℝ =
      ⟪gradient f x, (hessianOperator f x).inverse (gradient f x)⟫_ℝ +
      ⟪hessianOperator f x (scaledAffineDirection f hdim x - newtonDirection f x),
        scaledAffineDirection f hdim x - newtonDirection f x⟫_ℝ := by
  let d := newtonDirection f x
  let v := scaledAffineDirection f hdim x - d
  have hv : ⟪gradient f x, v⟫_ℝ = 0 := scaledAffineDirection_error_tangent f x hdim
  have hd : hessianOperator f x d = -gradient f x := newtonDirection_hessian f x Q hQ
  have he : scaledAffineDirection f hdim x = d + v := by dsimp [v]; abel
  have hsym : ⟪hessianOperator f x v, d⟫_ℝ = ⟪v, hessianOperator f x d⟫_ℝ :=
    hessianOperator_symmetric hf v d
  have hc : ⟪v, gradient f x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  change ⟪hessianOperator f x (scaledAffineDirection f hdim x), scaledAffineDirection f hdim x⟫_ℝ =
    _ + ⟪hessianOperator f x v, v⟫_ℝ
  rw [he, map_add, inner_add_left, inner_add_right, inner_add_right, hsym, hd]
  simp only [inner_neg_left, inner_neg_right, hv, hc, neg_zero, add_zero, zero_add]
  have hn := newtonDirection_energy f x Q hQ
  change ⟪hessianOperator f x d, d⟫_ℝ = _ at hn
  rw [hd, inner_neg_left] at hn
  linarith

theorem hessian_energy_norm_bound (f : E → ℝ) (x u : E) :
    ⟪hessianOperator f x u, u⟫_ℝ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖hessianOperator f x u‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ (‖hessianOperator f x‖ * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right ((hessianOperator f x).le_opNorm u) (norm_nonneg _)
    _ = _ := by rw [hessianOperator_norm]; ring

end YAND
