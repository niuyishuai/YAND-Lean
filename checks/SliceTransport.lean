import YAND
noncomputable section
open Filter Module Set Submodule MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace SliceTransportValidation
open YAND
abbrev V := EuclideanSpace ℝ (Fin 3)

theorem originalLocalization {g : V} {b : OrthonormalBasis (Fin 2 ⊕ Unit) ℝ V}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (f : V → ℝ) (z : V)
    (hloc : SlicesLocalize f z g) :
    ∀ U ∈ 𝓝 (0 : gradientTangentSpace g × ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ u : gradientTangentSpace g,
        tangentNormalFunction hg hb f z (u, -h) ≤ tangentNormalFunction hg hb f z 0 →
        (u, -h) ∈ U :=
  hloc.normalSection hg hb

theorem actualCentroidAndParameter {g : V} {b : OrthonormalBasis (Fin 2 ⊕ Unit) ℝ V}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (f : V → ℝ) (z : V)
    (v : gradientTangentSpace g)
    (hm : ∀ᶠ h : ℝ in 𝓝[>] 0,
      let s := {u : gradientTangentSpace g | tangentNormalFunction hg hb f z (u, -h) ≤
        tangentNormalFunction hg hb f z 0}
      MeasurableSet s ∧ 0 < volume s ∧ volume s < ⊤ ∧ IntegrableOn (fun u => u) s)
    (hv : Tendsto (fun h : ℝ => h⁻¹ •
      (⨍ u in {u : gradientTangentSpace g | tangentNormalFunction hg hb f z (u, -h) ≤
        tangentNormalFunction hg hb f z 0}, u)) (𝓝[>] 0) (𝓝 v)) :
    (∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid f z g C) ∧
    Tendsto (fun C : ℝ => (-C)⁻¹ • (sliceCentroid f z g C - z)) (𝓝[<] 0)
      (𝓝 (‖g‖⁻¹ • ((v : V) - ‖g‖⁻¹ • g))) :=
  ⟨sliceHasCentroid_of_normalSection hg hb f z hm,
    sliceCentroid_tendsto_of_normalSection hg hb f z v hv⟩

end SliceTransportValidation
#print axioms SliceTransportValidation.originalLocalization
#print axioms SliceTransportValidation.actualCentroidAndParameter
