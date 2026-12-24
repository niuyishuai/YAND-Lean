import YAND
open Set
open scoped InnerProductSpace
namespace SliceCentroidValidation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem wholeSlice (f : E → ℝ) (z : E) {g : E} (hg : g ≠ 0) (C : ℝ) :
    (fun u : YAND.gradientTangentSpace g => z + YAND.sliceNormalOffset g C + (u : E)) ''
      YAND.tangentSublevelSlice f z g C = YAND.ambientSublevelSlice f z g C :=
  YAND.tangentSublevelSlice_image f z hg C

theorem scaledNormal (f : E → ℝ) (z : E) {g : E} (hg : g ≠ 0) {C : ℝ} (hC : C < 0) :
    ⟪g, (-C)⁻¹ • (YAND.sliceCentroid f z g C - z)⟫_ℝ = -1 :=
  YAND.sliceCentroid_scaled_inner f z hg hC.ne

end SliceCentroidValidation
#check YAND.Paper.SliceCentroidClaim
#print axioms SliceCentroidValidation.wholeSlice
#print axioms SliceCentroidValidation.scaledNormal
