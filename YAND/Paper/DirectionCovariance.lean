import YAND.Paper.DirectionCovarianceClaims
import YAND.AffineGeometry.DirectionCovarianceScale
namespace YAND.Paper
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem direction_covariance : DirectionCovarianceClaim ι E := by
  intro hdim B _hdet f z g q hf hg hq hgn hqn hHg hHq
  obtain ⟨c, hc, he⟩ := analyticAffineDirection_covariant hdim B hf hg hq hgn hqn hHg hHq
  refine ⟨c, hc, ?_⟩
  simpa only [map_smul, ContinuousLinearEquiv.symm_apply_apply] using congrArg B.symm he

theorem isotropic_direction : IsotropicDirectionClaim ι E := by
  intro hdim ρ hρ f z g q hf hg hq hgn hqn hHg hHq
  exact analyticAffineDirection_isotropic hdim hρ hf hg hq hgn hqn hHg hHq

end YAND.Paper
