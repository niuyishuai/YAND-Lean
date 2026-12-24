import YAND.Paper.GeometricCorrespondences

open scoped ContDiff
namespace AffineCorrespondenceValidation
open YAND YAND.Paper

/-- Test the displacement law starting with existence on the image side.
Both a translation and an arbitrary invertible linear part are allowed. -/
theorem centroid_displacement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (B : E ≃L[ℝ] E) (b x : E) (φ : E → ℝ) (C : ℝ) :
    let F := fun u => B u + b
    let y := F x
    let f := φ ∘ F
    let g := gradient f x
    let q := gradient φ y
    ContDiffAt ℝ 2 φ y → g ≠ 0 → SliceHasCentroid φ y q C →
    sliceCentroid φ y q C - y = B (sliceCentroid f x g C - x) := by
  intro F y f g q hφ hg hm
  obtain ⟨_, _, _, _, _, hreg⟩ := geometric_correspondences E B b x φ hφ
  obtain ⟨_, _, hs⟩ := hreg hg
  obtain ⟨_, hiff, he⟩ := hs C
  rw [he (hiff.mpr hm), map_sub]
  exact add_sub_add_right_eq_sub _ _ _

#print axioms centroid_displacement
#print axioms YAND.Paper.geometric_correspondences
end AffineCorrespondenceValidation
