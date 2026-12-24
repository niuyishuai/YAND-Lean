import YAND.AffineGeometry.SliceCentroid
import YAND.AffineGeometry.LevelNormalDirection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Filter MeasureTheory Module Set Submodule
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A genuine regular gradient gives derivative one along the slice's normal offset. -/
theorem hasDerivAt_normalSlice {f : E → ℝ} {z g : E}
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0) :
    HasDerivAt (fun C : ℝ => f (z + sliceNormalOffset g C)) 1 0 := by
  have hp : HasDerivAt (fun C : ℝ => z + sliceNormalOffset g C)
      ((1 / ‖g‖ ^ 2) • g) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const (‖g‖ ^ 2)).smul_const g).const_add z
  have hf : HasFDerivAt f (innerSL ℝ g) (z + sliceNormalOffset g 0) := by
    simpa [sliceNormalOffset] using hgrad
  have h := hf.comp_hasDerivAt 0 hp
  convert! h using 1
  simp only [innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    one_div, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Negative small slice parameters have a genuine point in the sublevel set. -/
theorem normalSlice_eventually_sublevel {f : E → ℝ} {z g : E}
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0) :
    ∀ᶠ C : ℝ in 𝓝[<] 0, f (z + sliceNormalOffset g C) ≤ f z := by
  have ht := (hasDerivAt_normalSlice hgrad hg).tendsto_slope_zero_left
  have he : ∀ᶠ C : ℝ in 𝓝[<] 0,
      0 < C⁻¹ * (f (z + sliceNormalOffset g C) - f z) := by
    simpa only [zero_add, sliceNormalOffset, zero_div, zero_smul, add_zero,
      smul_eq_mul] using ht.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, he] with C hC he
  have hi : C⁻¹ < 0 := inv_neg''.mpr hC
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- In ambient dimension one the genuine tangent space has only its zero vector. -/
theorem gradientTangentSpace_subsingleton_of_finrank_one {g : E}
    (hdim : finrank ℝ E = 1) (hg : g ≠ 0) : Subsingleton (gradientTangentSpace g) := by
  let : Fact (finrank ℝ E = 0 + 1) := ⟨hdim⟩
  apply (Module.finrank_zero_iff (R := ℝ)).mp
  exact Submodule.finrank_orthogonal_span_singleton (n := 0) hg

/-- Zero-dimensional full sections possess their ordinary finite positive-volume centroid. -/
theorem sliceHasCentroid_of_tangent_subsingleton {f : E → ℝ} {z g : E}
    [Subsingleton (gradientTangentSpace g)]
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0) :
    ∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid f z g C := by
  filter_upwards [normalSlice_eventually_sublevel hgrad hg] with C hC
  have hs : tangentSublevelSlice f z g C = univ := by
    ext u
    have hu : u = 0 := Subsingleton.elim _ _
    simp [tangentSublevelSlice, hu, hC]
  unfold SliceHasCentroid
  rw [hs]
  refine ⟨MeasurableSet.univ, isOpen_univ.measure_pos volume univ_nonempty,
    isCompact_univ.measure_lt_top, ?_⟩
  have hid : (fun u : gradientTangentSpace g => u) = fun _ => 0 := by
    funext u
    exact Subsingleton.elim _ _
  rw [hid]
  exact integrableOn_zero

/-- The totalized centroid agrees with the unique affine hyperplane point in dimension zero. -/
theorem sliceCentroid_of_tangent_subsingleton (f : E → ℝ) (z g : E)
    [Subsingleton (gradientTangentSpace g)] (C : ℝ) :
    sliceCentroid f z g C = z + sliceNormalOffset g C := by
  have h : (⨍ u in tangentSublevelSlice f z g C, u) = (0 : gradientTangentSpace g) :=
    Subsingleton.elim _ _
  simp [sliceCentroid, h]

omit [MeasurableSpace E] [BorelSpace E] in
/-- There is no tangential correction when the tangent coordinate type is empty. -/
theorem analyticAffineDirection_zeroDim (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card (Fin 0) + 1) (hg : g ≠ 0) :
    analyticAffineDirection (ι := Fin 0) f z g hdim hg = -(‖g‖⁻¹ • g) := by
  let b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
  have hb : b (Sum.inr ()) = ‖g‖⁻¹ • g :=
    Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)
  change orthonormalCoordinateFrame b _ = _
  simp [orthonormalCoordinateFrame_apply, levelAffineDirection, hb]

/-- The exact slice-centroid assertion in ambient dimension one, including existence. -/
theorem sliceCentroid_zeroDim {f : E → ℝ} {z g : E}
    (hdim : finrank ℝ E = Fintype.card (Fin 0) + 1)
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0) :
    (∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid f z g C) ∧
    Tendsto (fun C : ℝ => (-C)⁻¹ • (sliceCentroid f z g C - z))
      (𝓝[<] (0 : ℝ))
      (𝓝 (‖g‖⁻¹ • analyticAffineDirection (ι := Fin 0) f z g hdim hg)) := by
  let := gradientTangentSpace_subsingleton_of_finrank_one (by simpa using hdim) hg
  refine ⟨sliceHasCentroid_of_tangent_subsingleton hgrad hg, ?_⟩
  rw [analyticAffineDirection_zeroDim]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with C hC
  have hc : C ≠ 0 := ne_of_lt hC
  rw [sliceCentroid_of_tangent_subsingleton, add_sub_cancel_left,
    sliceNormalOffset, smul_smul, smul_neg, smul_smul]
  have hs : (-C)⁻¹ * (C / ‖g‖ ^ 2) = -(‖g‖⁻¹ * ‖g‖⁻¹) := by
    field_simp
  rw [hs, neg_smul]

end YAND
