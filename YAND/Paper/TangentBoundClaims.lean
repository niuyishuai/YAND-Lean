import YAND.AffineGeometry.LevelNormalDirection
import Mathlib.Analysis.Calculus.Gradient.Basic

open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND.Paper
set_option maxSynthPendingDepth 10

/-- The pointwise content of Remark 7.2; uniform constants give the stated regional bound. -/
def AnalyticTangentBoundClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (x : E) (m M B G : ℝ)
    (hdim : finrank ℝ E = Fintype.card ι + 1),
    ContDiffAt ℝ 3 f x → 0 < m →
    (∀ u : gradientTangentSpace (gradient f x),
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) x u.val u.val) →
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M →
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ B → ‖gradient f x‖ ≤ G →
    ∀ hg : gradient f x ≠ 0,
      let d := analyticAffineDirection f x (gradient f x) hdim hg
      let T := M / m + Fintype.card ι * G * B / ((Fintype.card ι + 2) * m ^ 2)
      ‖d + ‖gradient f x‖⁻¹ • gradient f x‖ ≤ T ∧ ‖d‖ ^ 2 ≤ 1 + T ^ 2

end YAND.Paper
