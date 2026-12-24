import YAND.Analysis.CentroidLinearChange

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
namespace YAND

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Transport of ordinary volume and first moments between two different Euclidean spaces.
The translation matters when the chosen origins of two slice planes do not correspond. -/
theorem affineImage_centroid (A : V ≃L[ℝ] W) (p : W) {s : Set V} {t : Set W}
    (ht : (fun u => A u + p) '' s = t)
    (hs : MeasurableSet s) (hp : 0 < volume s) (hf : volume s < ⊤)
    (hi : IntegrableOn (fun u => u) s) :
    MeasurableSet t ∧ 0 < volume t ∧ volume t < ⊤ ∧ IntegrableOn (fun v => v) t ∧
      (⨍ v in t, v) = A (⨍ u in s, u) + p := by
  let e := (A.toHomeomorph.trans (Homeomorph.addRight p)).toMeasurableEquiv
  have him : e '' s = t := ht
  have hpre : e ⁻¹' t = s := by rw [← him, e.injective.preimage_image]
  let μ : Measure W := (volume : Measure V).map A
  have : IsAddHaarMeasure μ := A.isAddHaarMeasure_map volume
  let K := (stdOrthonormalBasis ℝ W).toBasis.parallelepiped
  let c : ℝ≥0∞ := μ K
  have hc : c ≠ 0 := (measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hcfin : c ≠ ⊤ := K.isCompact.measure_ne_top
  have hvol : (volume : Measure W) K = 1 := (stdOrthonormalBasis ℝ W).volume_parallelepiped
  have hnorm : (volume : Measure W) = addHaarMeasure K := by
    calc
      volume = (volume : Measure W) K • addHaarMeasure K := addHaarMeasure_unique volume K
      _ = _ := by rw [hvol, one_smul]
  have hμ : μ = c • volume := by rw [hnorm]; exact addHaarMeasure_unique μ K
  have hmap : (volume : Measure V).map e = c • volume := by
    change (volume : Measure V).map ((· + p) ∘ A) = _
    rw [← Measure.map_map (g := fun w : W => w + p) (by fun_prop) A.continuous.measurable]
    change μ.map (· + p) = _
    rw [hμ, Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
  have hmass : c * volume t = volume s := by
    have h := e.map_apply (μ := (volume : Measure V)) t
    rw [hpre, hmap] at h
    exact h
  have htpos : 0 < volume t := by
    by_contra! hn
    rw [nonpos_iff_eq_zero.mp hn, mul_zero] at hmass
    exact hp.ne' hmass.symm
  have htfin : volume t < ⊤ := by
    by_contra! hn
    rw [top_le_iff.mp hn, ENNReal.mul_top hc] at hmass
    exact hf.ne hmass.symm
  have hlin : IntegrableOn (fun u => A u) s := (A.integrable_comp_iff).mpr hi
  have hconst : IntegrableOn (fun _ : V => p) s := integrableOn_const hf.ne
  have hsum : IntegrableOn (fun u => A u + p) s := hlin.add hconst
  have htarget : IntegrableOn (fun v => v) t ((volume : Measure V).map e) := by
    unfold IntegrableOn
    rw [e.restrict_map, hpre, integrable_map_equiv]
    exact hsum
  rw [hmap, IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc hcfin] at htarget
  refine ⟨him ▸ e.measurableSet_image.mpr hs, htpos, htfin, htarget, ?_⟩
  have hav := setAverage_map_equiv e volume (fun v : W => v) t
  rw [hmap, Measure.restrict_smul, average_smul_measure _ hc hcfin, hpre] at hav
  calc
    (⨍ v in t, v) = ⨍ u in s, A u + p := hav
    _ = (⨍ u in s, A u) + p := by rw [setAverage_fun_add hlin hconst, setAverage_const hp.ne' hf.ne]
    _ = A (⨍ u in s, u) + p := by rw [setAverage_eq, setAverage_eq, A.integral_comp_comm, map_smul]

end YAND
