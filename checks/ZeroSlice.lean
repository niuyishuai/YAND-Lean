import YAND
noncomputable section
open Filter MeasureTheory Module Set
open scoped Topology InnerProductSpace ContDiff
namespace ZeroSliceValidation
open YAND
abbrev V := EuclideanSpace ℝ (Fin 1)

/-- The full accurate Thm 2.2 conclusion in its ambient one-dimensional branch. -/
theorem exactZeroDimensionalTarget (f : V → ℝ) (z g : V)
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0) :
    (∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid f z g C) ∧
    Tendsto (fun C : ℝ => (-C)⁻¹ • (sliceCentroid f z g C - z))
      (𝓝[<] (0 : ℝ))
      (𝓝 (‖g‖⁻¹ • analyticAffineDirection (ι := Fin 0) f z g (by simp) hg)) :=
  sliceCentroid_zeroDim (by simp) hgrad hg

/-- A concrete increasing one-variable function, with actual gradient and nonempty slices. -/
theorem linearExample :
    ∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid (fun x : ℝ => x) 0 1 C := by
  have hg : HasFDerivAt (fun x : ℝ => x) (innerSL ℝ (1 : ℝ)) 0 := by
    have h : innerSL ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      ext
      norm_num [innerSL_apply_apply]
    rw [h]
    exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  exact (sliceCentroid_zeroDim (by simp) hg (by norm_num)).1

end ZeroSliceValidation
#print axioms ZeroSliceValidation.exactZeroDimensionalTarget
#print axioms ZeroSliceValidation.linearExample
