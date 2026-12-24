import YAND.Analysis.CubicExpansion
noncomputable section
open MeasureTheory Metric Module
open scoped InnerProductSpace
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [Nonempty ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All three contractions occur before any symmetry of the trilinear form is used. -/
theorem sphere_cubic_moment_basis (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (l : ι) :
    (∫ θ : sphere (0 : E) 1, ⟪b l, (θ : E)⟫_ℝ * T θ θ θ ∂(volume : Measure E).toSphere) =
      ((volume : Measure E).toSphere.real Set.univ /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2))) *
        ((∑ j, T (b l) (b j) (b j)) + (∑ j, T (b j) (b l) (b j)) +
          (∑ j, T (b j) (b j) (b l))) := by
  classical
  rw [sphere_cubic_moment_expansion b T]
  simp_rw [sphereFourthMoment_formula b, b.inner_eq_ite]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite,
    mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    ← Finset.sum_mul]
  ring

end YAND
