import YAND
import YAND.AffineGeometry.QuadraticPotential

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace CentroidLimitValidation
open YAND

theorem sphereParameterIntegral :
    HasDerivAt (fun s : ℝ => ∫ _θ : sphere (0 : ℝ) 1, s ∂(volume : Measure ℝ).toSphere)
      ((volume : Measure ℝ).toSphere.real univ) 0 := by
  have h := hasDerivAt_integral_compactSlice_of_hasDerivAt (isCompact_sphere (0 : ℝ) 1)
    (volume : Measure ℝ).toSphere (fun p : ℝ × ℝ => p.1) isOpen_univ
    (by fun_prop) (a := 0) (by intro p hp; trivial)
    (fun _ => (1 : ℝ)) (fun _ => hasDerivAt_id 0)
  simpa only [integral_const, smul_eq_mul, mul_one] using h

theorem actualCentroidLimit {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (m : NormalizedSectionModel f) :
    Tendsto (fun s : ℝ => s⁻¹ • (⨍ y in m.rescaledSublevel s, y)) (𝓝[>] 0)
      (𝓝 ((m.volumeProfile 0)⁻¹ •
        (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (Real.sqrt 2 ^ n *
          (-(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 θ θ θ) / 3)) • (θ : EuclideanSpace ℝ (Fin n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere))) := by
  simpa using m.centroid_scaled_tendsto

set_option backward.isDefEq.respectTransparency false in
theorem quadraticZeroCentroidLimit :
    ∃ m : NormalizedSectionModel
        (quadraticPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 0),
      Tendsto (fun s : ℝ => s⁻¹ • (⨍ y in m.rescaledSublevel s, y)) (𝓝[>] 0) (𝓝 0) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hA : A.toLinearMap.IsSymmetric := by intro x y; rfl
  have hmodel : Nonempty (NormalizedSectionModel (quadraticPotential A 0 0)) := by
    apply exists_normalizedSectionModel (quadraticPotential_contDiff A 0 0 3).contDiffAt
    · simp [quadraticPotential]
    · rw [(quadraticPotential_hasFDerivAt A hA 0 0 0).fderiv]
      simp [A]
    · intro y
      rw [quadraticPotential_secondFDeriv A hA]
      change ⟪y, y⟫_ℝ = ‖y‖ ^ 2
      exact real_inner_self_eq_norm_sq y
  obtain ⟨m⟩ := hmodel
  refine ⟨m, ?_⟩
  have h := m.centroid_scaled_tendsto
  rw [quadraticPotential_thirdFDeriv A hA] at h
  simpa using h

end CentroidLimitValidation
#print axioms CentroidLimitValidation.sphereParameterIntegral
#print axioms CentroidLimitValidation.actualCentroidLimit
#print axioms CentroidLimitValidation.quadraticZeroCentroidLimit
