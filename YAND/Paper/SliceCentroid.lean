import YAND.AffineGeometry.SectionPotential
import YAND.Analysis.FullSectionCentroid
import YAND.AffineGeometry.ZeroDimensionalSlice
import YAND.AffineGeometry.SliceCentroidTransport
import YAND.AffineGeometry.SectionCentroidIdentification
import YAND.Analysis.PositiveHessianSection
import YAND.Analysis.LocalCentroidTrace
import YAND.Paper.SliceCentroidClaims

noncomputable section
open Filter Module Set MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace E] [BorelSpace E]

/-- Full slice-centroid consistency in positive tangent dimension, with only the manuscript hypotheses. -/
theorem sliceCentroid_posDim (hdim : finrank ℝ E = Fintype.card ι + 1)
    {f : E → ℝ} {z g : E} (hf : ContDiffAt ℝ 3 f z)
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0)
    (hpos : ∀ u : gradientTangentSpace g, u ≠ 0 → 0 < gradientTangentHessian f z g u u)
    (hloc : SlicesLocalize f z g) :
    (∀ᶠ C : ℝ in 𝓝[<] 0, SliceHasCentroid f z g C) ∧
    Tendsto (fun C : ℝ => (-C)⁻¹ • (sliceCentroid f z g C - z)) (𝓝[<] 0)
      (𝓝 (‖g‖⁻¹ • analyticAffineDirection (ι := ι) f z g hdim hg)) := by
  let b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
  have hb : b (Sum.inr ()) = ‖g‖⁻¹ • g :=
    Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)
  let K := gradientTangentSpace g
  let bt := normalTangentOrthonormalBasis hg hb
  let : Nontrivial K := ⟨⟨bt (Classical.choice ‹Nonempty ι›), 0, bt.orthonormal.ne_zero _⟩⟩
  let F : K × ℝ → ℝ := tangentNormalFunction hg hb f z
  have hF : ContDiffAt ℝ 3 F 0 := tangentNormalFunction_contDiffAt hg hb hf
  have hDF : fderiv ℝ F 0 = ‖g‖ • ContinuousLinearMap.snd ℝ K ℝ :=
    (tangentNormalFunction_hasFDerivAt hg hb hgrad).fderiv
  have hFP (u : K) (hu : u ≠ 0) : 0 < fderiv ℝ (fderiv ℝ F) 0 (u, 0) (u, 0) := by
    rw [tangentNormalFunction_secondFDeriv hg hb (hf.of_le (by norm_num))]
    exact hpos u hu
  obtain ⟨Φ, hΦ0, hΦ, hDΦ, hΦH, hΦP, he, hside⟩ :=
    exists_normalAligned_sectionPotential hF (norm_pos_iff.mpr hg) hDF hFP
  obtain ⟨A, _, _, _, hAA, ⟨model⟩⟩ := exists_positiveHessian_sectionModel hΦ hΦ0 hDΦ hΦP
  have hA (u : K) : fderiv ℝ (fderiv ℝ Φ) 0 (A u) (A u) = ‖u‖ ^ 2 := by
    have hc : ContDiffAt ℝ 2 Φ (A.toContinuousLinearMap 0) := by
      simpa using hΦ.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
    have ht : fderiv ℝ (fderiv ℝ (Φ ∘ A)) 0 u u = fderiv ℝ (fderiv ℝ Φ) 0 (A u) (A u) := by
      simpa using secondFDeriv_comp_continuousLinearMap A.toContinuousLinearMap hc u u
    exact ht.symm.trans (hAA u)
  have hQP (u : K) (hu : u ≠ 0) : 0 < ⟪tangentHessianOperator f z g u, u⟫_ℝ := by
    rw [tangentHessianOperator_inner]
    exact hpos u hu
  let Q := positiveOperatorEquiv (tangentHessianOperator f z g) hQP
  have hQ : Q.toContinuousLinearMap = tangentHessianOperator f z g := rfl
  have hfull := hloc.normalSection hg hb
  have hm := model.fullSection_eventually_hasMoments A F hside hfull
  have hv := model.fullSection_centroid_height_tendsto_trace A F hΦ bt hside hfull
  have hid := sectionPotential_centroid_eq_tangentAnalytic hg hb hf hgrad Φ hΦ hΦ0
    hDΦ hΦH he Q A hQ hA
  rw [hid] at hv
  have hd : analyticAffineDirection (ι := ι) f z g hdim hg =
      (tangentAnalyticVector f z g bt Q).val - ‖g‖⁻¹ • g := by
    change orthonormalCoordinateFrame b _ = _
    exact levelAffineDirection_tangentExpression hg hb hf Q hQ
  refine ⟨sliceHasCentroid_of_normalSection hg hb f z hm, ?_⟩
  rw [hd]
  exact sliceCentroid_tendsto_of_normalSection hg hb f z _ hv

end YAND

namespace YAND.Paper
/-- Thm 2.2, including ordinary centroid existence and the exact coefficient. -/
theorem sliceCentroid_consistency : SliceCentroidClaim := by
  intro n f z g hf hgrad hg hpos hloc
  cases n with
  | zero => exact sliceCentroid_zeroDim (by simp) hgrad hg
  | succ n => exact sliceCentroid_posDim (ι := Fin (n + 1)) (by simp) hf hgrad hg hpos hloc
end YAND.Paper
