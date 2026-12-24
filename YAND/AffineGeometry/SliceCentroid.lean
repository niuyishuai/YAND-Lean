import YAND.AffineGeometry.GradientTangent
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Filter MeasureTheory Module Set
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normal translation from the tangent plane to the actual slice plane. -/
noncomputable def sliceNormalOffset (g : E) (C : ℝ) : E := (C / ‖g‖ ^ 2) • g

/-- Tangent coordinates of the full ambient sublevel slice, including remote components. -/
def tangentSublevelSlice (f : E → ℝ) (z g : E) (C : ℝ) :
    Set (gradientTangentSpace g) :=
  {u | f (z + sliceNormalOffset g C + (u : E)) ≤ f z}

/-- The ambient slice appearing in the manuscript. -/
def ambientSublevelSlice (f : E → ℝ) (z g : E) (C : ℝ) : Set E :=
  {x | ⟪g, x - z⟫_ℝ = C ∧ f x ≤ f z}

/-- Every sufficiently small negative slice lies inside each neighborhood of the base point. -/
def SlicesLocalize (f : E → ℝ) (z g : E) : Prop :=
  ∀ U ∈ 𝓝 z, ∀ᶠ C in 𝓝[<] (0 : ℝ), ambientSublevelSlice f z g C ⊆ U

/-- Existence of the ordinary finite-volume centroid, beyond the totalized average convention. -/
def SliceHasCentroid (f : E → ℝ) (z g : E) (C : ℝ) : Prop :=
  MeasurableSet (tangentSublevelSlice f z g C) ∧
  0 < volume (tangentSublevelSlice f z g C) ∧
  volume (tangentSublevelSlice f z g C) < ⊤ ∧
  IntegrableOn (fun u : gradientTangentSpace g => u) (tangentSublevelSlice f z g C)

/-- The actual centroid for the standard induced volume on the slice hyperplane. -/
noncomputable def sliceCentroid (f : E → ℝ) (z g : E) (C : ℝ) : E :=
  z + sliceNormalOffset g C +
    ((⨍ u in tangentSublevelSlice f z g C, u) : gradientTangentSpace g).val

end YAND

open Filter MeasureTheory Module Set Submodule
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sliceNormalOffset_inner {g : E} (hg : g ≠ 0) (C : ℝ) :
    ⟪g, sliceNormalOffset g C⟫_ℝ = C := by
  simp only [sliceNormalOffset, inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ C (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tangentSliceParam_inner (z : E) {g : E} (hg : g ≠ 0) (C : ℝ)
    (u : gradientTangentSpace g) :
    ⟪g, (z + sliceNormalOffset g C + (u : E)) - z⟫_ℝ = C := by
  have hu : ⟪g, (u : E)⟫_ℝ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
  rw [show (z + sliceNormalOffset g C + (u : E)) - z =
    sliceNormalOffset g C + (u : E) by abel, inner_add_right, sliceNormalOffset_inner hg, hu, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The coordinate slice includes exactly the manuscript's full ambient slice. -/
theorem tangentSublevelSlice_image (f : E → ℝ) (z : E) {g : E} (hg : g ≠ 0) (C : ℝ) :
    (fun u : gradientTangentSpace g => z + sliceNormalOffset g C + (u : E)) ''
      tangentSublevelSlice f z g C = ambientSublevelSlice f z g C := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨tangentSliceParam_inner z hg C u, hu⟩
  · rintro ⟨hplane, hf⟩
    have hv : x - z - sliceNormalOffset g C ∈ gradientTangentSpace g := by
      rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        hplane, sliceNormalOffset_inner hg, sub_self]
    let u : gradientTangentSpace g := ⟨x - z - sliceNormalOffset g C, hv⟩
    have he : z + sliceNormalOffset g C + (u : E) = x := by dsimp [u]; abel
    refine ⟨u, ?_, he⟩
    change f (z + sliceNormalOffset g C + (u : E)) ≤ f z
    rwa [he]

/-- The centroid has the original slice's normal component. Existence is a separate obligation. -/
theorem sliceCentroid_inner (f : E → ℝ) (z : E) {g : E} (hg : g ≠ 0) (C : ℝ) :
    ⟪g, sliceCentroid f z g C - z⟫_ℝ = C :=
  tangentSliceParam_inner z hg C _

theorem sliceCentroid_scaled_inner (f : E → ℝ) (z : E) {g : E}
    (hg : g ≠ 0) {C : ℝ} (hC : C ≠ 0) :
    ⟪g, (-C)⁻¹ • (sliceCentroid f z g C - z)⟫_ℝ = -1 := by
  rw [inner_smul_right, sliceCentroid_inner f z hg]
  field_simp

end YAND
