import YAND.AffineGeometry.ScaledDirection
import YAND.Core.LineSearch

open Module
open scoped ContDiff
namespace YAND.Paper
set_option maxSynthPendingDepth 10

def LocalUnitArmijoClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (z : E) (hdim : finrank ℝ E = Fintype.card ι + 1),
    ContDiffAt ℝ 3 f z → gradient f z = 0 →
    (∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) →
    ∀ sigma : ℝ, 0 < sigma → sigma < 1 / 2 →
      ∃ r > 0, ∀ x ∈ Metric.ball z r, Armijo f (gradient f) x (scaledAffineDirection f hdim x) 1 sigma

def LocalUnitStrongWolfeClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (z : E) (hdim : finrank ℝ E = Fintype.card ι + 1),
    ContDiffAt ℝ 3 f z → gradient f z = 0 →
    (∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) →
    ∀ c1 c2 : ℝ, 0 < c1 → c1 < 1 / 2 → c1 < c2 → c2 < 1 →
      ∃ r > 0, ∀ x ∈ Metric.ball z r,
        StrongWolfe f (gradient f) x (scaledAffineDirection f hdim x) 1 c1 c2

end YAND.Paper
