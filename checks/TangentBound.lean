import YAND

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace TangentBoundValidation
set_option maxSynthPendingDepth 10
open YAND

theorem currentRemark72 (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    YAND.Paper.AnalyticTangentBoundClaim ι E :=
  YAND.Paper.analytic_tangent_bound ι E

theorem normalizedPythagorean {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (x g : E) (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) :
    ‖analyticAffineDirection f x g hdim hg‖ ^ 2 =
      1 + ‖analyticAffineDirection f x g hdim hg + ‖g‖⁻¹ • g‖ ^ 2 :=
  analyticAffineDirection_norm_sq_decomposition f x g hdim hg

/-- A nonzero cubic contraction: inverse Hessian 1/2 and third coefficient 6. -/
theorem nonzeroCubicContraction (u : ℝ) :
    operatorTraceContraction (OrthonormalBasis.singleton Unit ℝ)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((6 : ℝ) • (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)) u = 3 * u := by
  simp [operatorTraceContraction, ContinuousLinearMap.smulRight_apply]
  ring

#print axioms currentRemark72
#print axioms normalizedPythagorean
#print axioms nonzeroCubicContraction
end TangentBoundValidation
