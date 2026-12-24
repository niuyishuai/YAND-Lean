import YAND.Analysis.MomentProfiles
import YAND.Analysis.SphereOdd
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem NormalizedSectionModel.volumeProfile_zero {f : E → ℝ} (m : NormalizedSectionModel f) :
    m.volumeProfile 0 = (volume : Measure E).toSphere.real univ *
      (Real.sqrt 2 ^ Module.finrank ℝ E / Module.finrank ℝ E) := by
  unfold volumeProfile
  have heq (θ : sphere (0 : E) 1) : m.radius (0, (θ : E)) = Real.sqrt 2 :=
    m.radius_zero θ (by simp)
  simp_rw [heq]
  rw [integral_const, smul_eq_mul]

theorem NormalizedSectionModel.momentProfile_zero {f : E → ℝ} (m : NormalizedSectionModel f) :
    m.momentProfile 0 = 0 := by
  unfold momentProfile
  have heq (θ : sphere (0 : E) 1) : m.radius (0, (θ : E)) = Real.sqrt 2 :=
    m.radius_zero θ (by simp)
  simp_rw [heq]
  exact sphere_integral_odd
    (fun x : E => (Real.sqrt 2 ^ (Module.finrank ℝ E + 1) / (Module.finrank ℝ E + 1)) • x)
    (by intro x; simp only [smul_neg])

theorem NormalizedSectionModel.hasDerivAt_volumeProfile_zero [Nontrivial E]
    {f : E → ℝ} (m : NormalizedSectionModel f) : HasDerivAt m.volumeProfile 0 0 := by
  have hodd : (∫ θ : sphere (0 : E) 1,
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) ∂(volume : Measure E).toSphere) = 0 :=
    sphere_integral_odd (fun x : E => (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 x x x))
      (by intro x; simp only [map_neg, neg_apply, neg_neg])
  have h := m.hasDerivAt_volumeProfile
  simpa only [integral_const_mul, integral_div, integral_neg, hodd, neg_zero, zero_div, mul_zero] using h

end YAND
