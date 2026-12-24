import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Homeomorph.Lemmas

open MeasureTheory Set Metric Module
open scoped Pointwise
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction of an actual orthogonal map to the actual Euclidean unit sphere. -/
noncomputable def orthogonalSphereMap (A : E ≃ₗᵢ[ℝ] E) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  A.toHomeomorph.subtype (fun x => by simp [A.norm_map])

theorem orthogonalSphereMap_coe (A : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1) :
    (orthogonalSphereMap A x : E) = A (x : E) := rfl

theorem sphere_cone_preimage (A : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (orthogonalSphereMap A ⁻¹' s)) =
      A ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨r, hr, A u, ⟨orthogonalSphereMap A u, hu, rfl⟩, (A.map_smul r (u : E)).symm⟩
  · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, he⟩
    refine ⟨r, hr, A.symm u, ⟨(orthogonalSphereMap A).symm u, ?_, rfl⟩, ?_⟩
    · simpa using hu
    · have hh := congrArg A.symm he
      simpa only [map_smul, LinearIsometryEquiv.symm_apply_apply] using hh

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal maps preserve the standard cone-induced spherical surface measure. -/
theorem orthogonalSphereMap_measurePreserving (A : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (orthogonalSphereMap A)
      (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(orthogonalSphereMap A).continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (orthogonalSphereMap A).continuous.measurable hs,
    Measure.toSphere_apply' _ ((orthogonalSphereMap A).continuous.measurable hs),
    Measure.toSphere_apply' _ hs, sphere_cone_preimage]
  congr 1
  have hh := A.toHomeomorph.measurableEmbedding.map_apply (volume : Measure E)
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  change (Measure.map A volume) (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
    volume (A ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s))) at hh
  rw [A.measurePreserving.map_eq] at hh
  exact hh.symm

theorem sphere_integral_orthogonal (A : E ≃ₗᵢ[ℝ] E)
    (F : sphere (0 : E) 1 → ℝ) :
    (∫ x, F (orthogonalSphereMap A x) ∂(volume : Measure E).toSphere) =
      ∫ x, F x ∂(volume : Measure E).toSphere :=
  (orthogonalSphereMap_measurePreserving A).integral_comp
    (orthogonalSphereMap A).measurableEmbedding F

end YAND
