import YAND.Analysis.CompactParameterIntegral
import YAND.Analysis.NormalizedSection
import YAND.Analysis.SphereNormalization
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The angular volume expression extending the actual small positive-scale volumes. -/
def NormalizedSectionModel.volumeProfile {f : E → ℝ} (m : NormalizedSectionModel f) (s : ℝ) : ℝ :=
  ∫ θ : sphere (0 : E) 1, m.radius (s, (θ : E)) ^ Module.finrank ℝ E / Module.finrank ℝ E
    ∂(volume : Measure E).toSphere

/-- The angular vector first moment expression at arbitrary parameter values. -/
def NormalizedSectionModel.momentProfile {f : E → ℝ} (m : NormalizedSectionModel f) (s : ℝ) : E :=
  ∫ θ : sphere (0 : E) 1,
    (m.radius (s, (θ : E)) ^ (Module.finrank ℝ E + 1) / (Module.finrank ℝ E + 1)) • (θ : E)
      ∂(volume : Measure E).toSphere

theorem NormalizedSectionModel.hasDerivAt_volumeProfile [Nontrivial E]
    {f : E → ℝ} (m : NormalizedSectionModel f) :
    HasDerivAt m.volumeProfile
      (∫ θ : sphere (0 : E) 1, Real.sqrt 2 ^ (Module.finrank ℝ E - 1) *
        (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3)
        ∂(volume : Measure E).toSphere) 0 := by
  let n := Module.finrank ℝ E
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  apply hasDerivAt_integral_compactSlice_of_hasDerivAt (isCompact_sphere (0 : E) 1)
    (volume : Measure E).toSphere (fun p : ℝ × E => m.radius p ^ n / n)
    m.isOpen_domain (m.radius_contDiff.pow n |>.div_const _)
    m.contains_zero_sphere
  intro θ
  have h := ((m.radius_scale_derivative θ (by simp)).pow n).div_const (n : ℝ)
  convert h using 1
  rw [m.radius_zero θ (by simp)]
  field_simp
  dsimp [n]
  ring

theorem NormalizedSectionModel.hasDerivAt_momentProfile
    {f : E → ℝ} (m : NormalizedSectionModel f) :
    HasDerivAt m.momentProfile
      (∫ θ : sphere (0 : E) 1, (Real.sqrt 2 ^ Module.finrank ℝ E *
        (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3)) • (θ : E)
        ∂(volume : Measure E).toSphere) 0 := by
  let n := Module.finrank ℝ E
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  apply hasDerivAt_integral_compactSlice_of_hasDerivAt (isCompact_sphere (0 : E) 1)
    (volume : Measure E).toSphere
    (fun p : ℝ × E => (m.radius p ^ (n + 1) / (n + 1)) • p.2)
    m.isOpen_domain ((m.radius_contDiff.pow (n + 1) |>.div_const _).smul contDiffOn_snd)
    m.contains_zero_sphere
  intro θ
  have h := (((m.radius_scale_derivative θ (by simp)).pow (n + 1)).div_const
    ((n : ℝ) + 1)).smul_const (θ : E)
  convert h using 1
  rw [m.radius_zero θ (by simp)]
  congr 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  dsimp [n]
  ring

end YAND

