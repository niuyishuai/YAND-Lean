import YAND.AffineGeometry.ScaledDirection
import YAND.AffineGeometry.AnalyticTangentBound

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem localAffineScale_pos_le (f : E → ℝ) (x : E)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x)
    {m : ℝ} (hm : 0 < m) (hco : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ)
    (hg : gradient f x ≠ 0) :
    0 < localAffineScale f x ∧ localAffineScale f x ≤ ‖gradient f x‖ / m := by
  rw [localAffineScale_eq f x Q hQ]
  refine ⟨div_pos (coercive_inverse_inner_pos Q hm hco hg) (norm_pos_iff.mpr hg), ?_⟩
  calc
    _ ≤ (m⁻¹ * ‖gradient f x‖ ^ 2) / ‖gradient f x‖ :=
      div_le_div_of_nonneg_right (coercive_inverse_quadratic_bound Q hm hco _) (norm_nonneg _)
    _ = _ := by field_simp

theorem scaledAffineDirection_error_bound_of_equivs (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : gradient f x ≠ 0)
    (hf : ContDiffAt ℝ 3 f x)
    (Q : E ≃L[ℝ] E) (hQ : Q.toContinuousLinearMap = hessianOperator f x)
    (P : gradientTangentSpace (gradient f x) ≃L[ℝ] gradientTangentSpace (gradient f x))
    (hP : P.toContinuousLinearMap = tangentHessianOperator f x (gradient f x))
    {m : ℝ} (hm : 0 < m)
    (hco : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪Q u, u⟫_ℝ)
    (hpc : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪P u, u⟫_ℝ) :
    ‖scaledAffineDirection f hdim x - newtonDirection f x‖ ≤
      Fintype.card ι * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ * ‖gradient f x‖ ^ 2 /
        ((Fintype.card ι + 2) * m ^ 3) := by
  let g := gradient f x
  let b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
  have hb : b (Sum.inr ()) = ‖g‖⁻¹ • g :=
    Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)
  let w := (toDual ℝ (gradientTangentSpace g)).symm
    (operatorTraceContraction (normalTangentOrthonormalBasis hg hb)
      P.symm.toContinuousLinearMap (tangentThirdOperator f x g))
  have hw : ‖w‖ ≤ Fintype.card ι / m * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
    change ‖(toDual ℝ (gradientTangentSpace g)).symm _‖ ≤ _
    rw [(toDual ℝ (gradientTangentSpace g)).symm.norm_map]
    exact tangentCubicContraction_bound f x g (normalTangentOrthonormalBasis hg hb) P hm hpc
  have hv := (coercive_inverse_norm_apply_le P hm hpc w).trans
    (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hm.le))
  have hη := localAffineScale_pos_le f x Q hQ hm hco hg
  have he := scaledAffineDirection_cubicCorrection f x hdim hg hf Q hQ P hP
    (coercive_inverse_inner_pos Q hm hco hg).ne'
  change scaledAffineDirection f hdim x - newtonDirection f x =
    -(localAffineScale f x * (‖g‖ / (Fintype.card ι + 2))) • (P.symm w).val at he
  rw [he, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (mul_nonneg hη.1.le (by positivity))]
  change localAffineScale f x * (‖g‖ / (Fintype.card ι + 2)) * ‖P.symm w‖ ≤ _
  calc
    _ ≤ (‖g‖ / m) * (‖g‖ / (Fintype.card ι + 2)) *
        (m⁻¹ * (Fintype.card ι / m * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hη.2 (by positivity)) hv
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring

/-- Pointwise quadratic-in-gradient error from the original actual Hessian lower bound. -/
theorem scaledAffineDirection_error_bound (f : E → ℝ) (x : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hf : ContDiffAt ℝ 3 f x)
    {m : ℝ} (hm : 0 < m)
    (hH : ∀ u : E, m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u u) :
    ‖scaledAffineDirection f hdim x - newtonDirection f x‖ ≤
      Fintype.card ι * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ * ‖gradient f x‖ ^ 2 /
        ((Fintype.card ι + 2) * m ^ 3) := by
  by_cases hg : gradient f x = 0
  · simp [scaledAffineDirection_of_stationary f hdim x hg, newtonDirection, hg]
  · have hco : ∀ u : E, m * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫_ℝ := by
      intro u
      rw [hessianOperator_inner]
      exact hH u
    have hpc : ∀ u : gradientTangentSpace (gradient f x),
        m * ‖u‖ ^ 2 ≤ ⟪tangentHessianOperator f x (gradient f x) u, u⟫_ℝ := by
      intro u
      rw [tangentHessianOperator_inner]
      exact hH u.val
    let Q := positiveOperatorEquiv (hessianOperator f x) (coercive_operator_strict _ hm hco)
    let P := positiveOperatorEquiv (tangentHessianOperator f x (gradient f x))
      (coercive_operator_strict _ hm hpc)
    exact scaledAffineDirection_error_bound_of_equivs f x hdim hg hf Q rfl P rfl hm hco hpc

end YAND
