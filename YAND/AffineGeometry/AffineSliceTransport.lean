import YAND.AffineGeometry.AffineLevelTransport
import YAND.AffineGeometry.SliceCentroid
import YAND.Analysis.AffineCentroidTransport

noncomputable section
open Set Submodule MeasureTheory
open scoped InnerProductSpace
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The affine map between the full slices includes the shift between their orthogonal feet. -/
theorem affineSlice_centroids (B : E ≃L[ℝ] E) (b x : E) (φ : E → ℝ) {g q : E}
    (h : ∀ w, ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ) (hg : g ≠ 0) (C : ℝ) :
    let F := fun u => B u + b
    let f := φ ∘ F
    (SliceHasCentroid f x g C ↔ SliceHasCentroid φ (F x) q C) ∧
    (SliceHasCentroid f x g C → sliceCentroid φ (F x) q C = F (sliceCentroid f x g C)) := by
  let F := fun u => B u + b
  let f := φ ∘ F
  let s := tangentSublevelSlice f x g C
  let t := tangentSublevelSlice φ (F x) q C
  let A := affineTangentEquiv B h
  have hq := (affinePairing_regular_iff B h).mp hg
  let p : gradientTangentSpace q := ⟨B (sliceNormalOffset g C) - sliceNormalOffset q C, by
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, ← h,
      sliceNormalOffset_inner hg, sliceNormalOffset_inner hq, sub_self]⟩
  have hcoord (u : gradientTangentSpace g) :
      F x + sliceNormalOffset q C + ((A u + p : gradientTangentSpace q) : E) =
        F (x + sliceNormalOffset g C + (u : E)) := by
    change B x + b + sliceNormalOffset q C +
      (B u + (B (sliceNormalOffset g C) - sliceNormalOffset q C)) = B _ + b
    rw [map_add, map_add]
    abel
  have hmem (u : gradientTangentSpace g) : A u + p ∈ t ↔ u ∈ s := by
    change φ (F x + sliceNormalOffset q C + ((A u + p : gradientTangentSpace q) : E)) ≤ _ ↔ _
    rw [hcoord]
    rfl
  have hst : (fun u => A u + p) '' s = t := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hmem u).mpr hu
    · intro hv
      let u := A.symm (v - p)
      have e : A u + p = v := by simp [u]
      exact ⟨u, (hmem u).mp (e ▸ hv), e⟩
  have hts : (fun v => A.symm v + -A.symm p) '' t = s := by
    rw [← hst, image_image]
    simp [map_add]
  have forward (hs : SliceHasCentroid f x g C) :=
    affineImage_centroid A p hst hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  constructor
  · constructor
    · intro hs
      obtain ⟨hm, hp, hf, hi, _⟩ := forward hs
      exact ⟨hm, hp, hf, hi⟩
    · intro ht
      obtain ⟨hm, hp, hf, hi, _⟩ := affineImage_centroid A.symm (-A.symm p) hts
        ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
      exact ⟨hm, hp, hf, hi⟩
  · intro hs
    obtain ⟨_, _, _, _, hav⟩ := forward hs
    change F x + sliceNormalOffset q C + ((⨍ v in t, v) : gradientTangentSpace q).val =
      F (x + sliceNormalOffset g C + ((⨍ u in s, u) : gradientTangentSpace g).val)
    rw [hav]
    exact hcoord _

end YAND
