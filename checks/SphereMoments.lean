import YAND
open MeasureTheory Metric
namespace SphereMomentValidation

theorem lemma23 : YAND.Paper.SphereFourthMomentClaim :=
  YAND.Paper.sphere_fourthMoment

/-- The zero-dimensional sphere in the one-dimensional ambient space is covered. -/
theorem dimensionOne :
    (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (θ : EuclideanSpace ℝ (Fin 1)) 0 ^ 4
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real Set.univ := by
  have hh := YAND.Paper.sphere_fourthMoment 1 (by decide) 0 0 0 0
  have hp (x : ℝ) : x * x * x * x = x ^ 4 := by ring
  norm_num [hp] at hh
  simpa only [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Nat.cast_one, one_mul] using hh

end SphereMomentValidation
#print axioms SphereMomentValidation.lemma23
#print axioms SphereMomentValidation.dimensionOne
