import YAND.AffineGeometry.SliceCentroid
import YAND.AffineGeometry.LevelNormalDirection
open Filter MeasureTheory Module Set
open scoped Topology InnerProductSpace ContDiff
namespace YAND.Paper
/-- Thm 2.2. The coefficient is fixed by the normal component.
The existence obligations are conclusions, not additional hypotheses. -/
def SliceCentroidClaim : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (z g : EuclideanSpace ℝ (Fin (n + 1)))
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z)
    (hg : g ≠ 0),
    (∀ v : gradientTangentSpace g, v ≠ 0 → 0 < gradientTangentHessian f z g v v) →
    SlicesLocalize f z g →
    (∀ᶠ C in 𝓝[<] (0 : ℝ), SliceHasCentroid f z g C) ∧
    Tendsto (fun C : ℝ => (-C)⁻¹ • (sliceCentroid f z g C - z))
      (𝓝[<] (0 : ℝ))
      (𝓝 (‖g‖⁻¹ • analyticAffineDirection (ι := Fin n) f z g (by simp) hg))
end YAND.Paper
