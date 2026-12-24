import YAND.AffineGeometry.ScaledDirection
import Mathlib.Analysis.Asymptotics.Lemmas

open Module Asymptotics
open scoped ContDiff Topology
namespace YAND.Paper
set_option maxSynthPendingDepth 10

/-- Lemma 7.15. The scaled affine direction agrees with the Newton step to first order. -/
def ScaledNewtonCoincidenceClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (z : E) (hdim : finrank ℝ E = Fintype.card ι + 1),
    ContDiffAt ℝ 3 f z → gradient f z = 0 →
    (∀ u : E, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z u u) →
    (fun x => scaledAffineDirection f hdim x - newtonDirection f x) =O[𝓝 z]
      (fun x => ‖x - z‖ ^ 2) ∧
    (fun x => (x - z) + scaledAffineDirection f hdim x) =O[𝓝 z]
      (fun x => ‖x - z‖ ^ 2) ∧
    (scaledAffineDirection f hdim) =O[𝓝 z] (fun x => ‖x - z‖) ∧
    scaledAffineDirection f hdim z = 0 ∧
    ContinuousAt (scaledAffineDirection f hdim) z

end YAND.Paper
