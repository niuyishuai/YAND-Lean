import YAND
noncomputable section
open Set Metric MeasureTheory
open scoped Topology
namespace RadialMomentValidation
open YAND

theorem genuineVolume {n : ℕ} [NeZero n]
    (R : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    volume.real (radialBody R) =
      ∫ θ, R θ ^ n / n ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  simpa using radialBody_volumeReal volume hR hpos

theorem genuineFirstMoment {n : ℕ} [NeZero n]
    (R : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (hR : Continuous R) (hpos : ∀ θ, 0 < R θ) :
    ∫ x in radialBody R, x =
      ∫ θ, (R θ ^ (n + 1) / (n + 1)) • (θ : EuclideanSpace ℝ (Fin n))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  simpa using radialBody_firstMoment volume hR hpos

theorem intervalVolume : volume.real (radialBody (fun _ : sphere (0 : ℝ) 1 => (2 : ℝ))) = 4 := by
  rw [radialBody_const_eq_closedBall (by norm_num)]
  norm_num [Real.closedBall_eq_Icc, measureReal_def]

theorem actualSection {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (m : NormalizedSectionModel f)
    {s : ℝ} (hs : 0 < s) (hsmall : s < m.scaleRadius) :
    MeasurableSet (m.rescaledSublevel s) ∧ 0 < volume (m.rescaledSublevel s) ∧
      volume (m.rescaledSublevel s) < ⊤ ∧
      IntegrableOn (fun x => x) (m.rescaledSublevel s) :=
  m.section_hasMoments volume hs hsmall

end RadialMomentValidation
#print axioms RadialMomentValidation.genuineVolume
#print axioms RadialMomentValidation.genuineFirstMoment
#print axioms RadialMomentValidation.intervalVolume
#print axioms RadialMomentValidation.actualSection
