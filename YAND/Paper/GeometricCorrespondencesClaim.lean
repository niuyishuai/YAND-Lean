import YAND.AffineGeometry.SliceCentroid
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set
open scoped InnerProductSpace ContDiff
namespace YAND.Paper

/-- Level geometry and ordinary slice centroids under an invertible affine change of coordinates. -/
def GeometricCorrespondencesClaim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (B : E ≃L[ℝ] E) (b x : E) (φ : E → ℝ),
    let F := fun u => B u + b
    let f := φ ∘ F
    let y := F x
    let g := gradient f x
    let q := gradient φ y
    ContDiffAt ℝ 2 φ y →
    F '' {u | f u = f x} = {v | φ v = φ y} ∧
    F '' {u | f u ≤ f x} = {v | φ v ≤ φ y} ∧
    g = B.toContinuousLinearMap.adjoint q ∧
    (∀ u v, fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ φ) y (B u) (B v)) ∧
    (g ≠ 0 ↔ q ≠ 0) ∧
    (g ≠ 0 →
      ((gradientTangentSpace g).map B.toLinearMap = gradientTangentSpace q) ∧
      ((∀ u : gradientTangentSpace g, u ≠ 0 → 0 < gradientTangentHessian f x g u u) ↔
       (∀ v : gradientTangentSpace q, v ≠ 0 → 0 < gradientTangentHessian φ y q v v)) ∧
      ∀ C, F '' ambientSublevelSlice f x g C = ambientSublevelSlice φ y q C ∧
        (SliceHasCentroid f x g C ↔ SliceHasCentroid φ y q C) ∧
        (SliceHasCentroid f x g C → sliceCentroid φ y q C = F (sliceCentroid f x g C)))

end YAND.Paper
