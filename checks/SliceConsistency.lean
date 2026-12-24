import YAND
noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace SliceConsistencyValidation

/-- Independent full statement: no supplied graph, centroid, inverse Hessian, or limit. -/
theorem actualManuscript (n : ℕ) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (z g : EuclideanSpace ℝ (Fin (n + 1)))
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z)
    (hg : g ≠ 0)
    (hpos : ∀ u : YAND.gradientTangentSpace g, u ≠ 0 →
      0 < YAND.gradientTangentHessian f z g u u)
    (hloc : YAND.SlicesLocalize f z g) :
    (∀ᶠ C in 𝓝[<] (0 : ℝ), YAND.SliceHasCentroid f z g C) ∧
    Tendsto (fun C : ℝ => (-C)⁻¹ • (YAND.sliceCentroid f z g C - z))
      (𝓝[<] (0 : ℝ))
      (𝓝 (‖g‖⁻¹ • YAND.analyticAffineDirection (ι := Fin n) f z g (by simp) hg)) :=
  YAND.Paper.sliceCentroid_consistency n f z g hf hgrad hg hpos hloc

end SliceConsistencyValidation
#print axioms SliceConsistencyValidation.actualManuscript
