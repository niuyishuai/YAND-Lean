import YAND.Paper.TangentBoundClaims
import YAND.AffineGeometry.AnalyticTangentBound

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND.Paper
set_option maxSynthPendingDepth 10

theorem analytic_tangent_bound (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    AnalyticTangentBoundClaim ι E := by
  intro f x m M B G hdim hf hm hA hM hB hG hg
  have hH : ‖hessianOperator f x‖ ≤ M := by rw [hessianOperator_norm]; exact hM
  have ht := analyticAffineDirection_tangentBound hdim hg hf hm hA hH hB hG
  refine ⟨ht, ?_⟩
  rw [analyticAffineDirection_norm_sq_decomposition]
  apply add_le_add_right
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans ht)).mpr ht

end YAND.Paper
