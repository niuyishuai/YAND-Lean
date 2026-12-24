import YAND.AffineGeometry.TangentAnalyticVector
import Mathlib.Analysis.Calculus.Gradient.Basic

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
set_option maxSynthPendingDepth 10
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The explicit tangential bound for the actual analytic affine-normal representative. -/
theorem analyticAffineDirection_tangentBound {f : E → ℝ} {x g : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0)
    (hf : ContDiffAt ℝ 3 f x) {m M B G : ℝ} (hm : 0 < m)
    (hA : ∀ u : gradientTangentSpace g,
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u.val u.val)
    (hM : ‖hessianOperator f x‖ ≤ M)
    (hB : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B) (hG : ‖g‖ ≤ G) :
    ‖analyticAffineDirection f x g hdim hg + ‖g‖⁻¹ • g‖ ≤
      M / m + Fintype.card ι * G * B / ((Fintype.card ι + 2) * m ^ 2) := by
  have hco : ∀ u : gradientTangentSpace g,
      m * ‖u‖ ^ 2 ≤ ⟪tangentHessianOperator f x g u, u⟫_ℝ := by
    intro u
    rw [tangentHessianOperator_inner]
    exact hA u
  let Q := positiveOperatorEquiv (tangentHessianOperator f x g)
    (coercive_operator_strict _ hm hco)
  have hQ : Q.toContinuousLinearMap = tangentHessianOperator f x g := rfl
  let b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
  have hb : b (Sum.inr ()) = ‖g‖⁻¹ • g :=
    Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)
  have he : analyticAffineDirection f x g hdim hg =
      (tangentAnalyticVector f x g (normalTangentOrthonormalBasis hg hb) Q).val - ‖g‖⁻¹ • g :=
    levelAffineDirection_tangentExpression hg hb hf Q hQ
  rw [he, sub_add_cancel]
  change ‖tangentAnalyticVector f x g (normalTangentOrthonormalBasis hg hb) Q‖ ≤ _
  have hc := tangentAnalyticVector_norm_le f x g hg (normalTangentOrthonormalBasis hg hb)
    Q hm hco
  apply hc.trans
  apply add_le_add (div_le_div_of_nonneg_right hM hm.le)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) hB (norm_nonneg _)
  exact mul_nonneg (by positivity) ((norm_nonneg g).trans hG)

theorem analyticAffineDirection_norm_sq_decomposition (f : E → ℝ) (x g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) :
    ‖analyticAffineDirection f x g hdim hg‖ ^ 2 =
      1 + ‖analyticAffineDirection f x g hdim hg + ‖g‖⁻¹ • g‖ ^ 2 := by
  have h := norm_add_sq_real (analyticAffineDirection f x g hdim hg) (‖g‖⁻¹ • g)
  have hn : ‖‖g‖⁻¹ • g‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hg]
  have hi : ⟪analyticAffineDirection f x g hdim hg, ‖g‖⁻¹ • g⟫_ℝ = -1 := by
    rw [real_inner_comm]
    exact analyticAffineDirection_normalComponent f x g hdim hg
  rw [hn, hi] at h
  linarith

end YAND
