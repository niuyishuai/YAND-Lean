import YAND.AffineGeometry.TangentHigherDerivatives
import YAND.Analysis.WhitenedTrace
import YAND.Analysis.ImplicitCubicContraction
import YAND.AffineGeometry.SectionPotentialCubic
noncomputable section
open Filter Module InnerProductSpace
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- The actual positive graph-potential centroid coefficient is the paper's intrinsic analytical tangent vector. -/
theorem sectionPotential_centroid_eq_tangentAnalytic {g : E}
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z)
    (Φ : gradientTangentSpace g → ℝ) (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = 0)
    (hDΦ : fderiv ℝ Φ 0 = 0)
    (hΦH : ∀ u v : gradientTangentSpace g, fderiv ℝ (fderiv ℝ Φ) 0 u v =
      fderiv ℝ (fderiv ℝ (tangentNormalFunction hg hb f z)) 0 (u, 0) (v, 0) / ‖g‖)
    (he : ∀ᶠ u in 𝓝 0, tangentNormalFunction hg hb f z (u, -Φ u) =
      tangentNormalFunction hg hb f z 0)
    (Q A : gradientTangentSpace g ≃L[ℝ] gradientTangentSpace g)
    (hQ : Q.toContinuousLinearMap = tangentHessianOperator f z g)
    (hA : ∀ u, fderiv ℝ (fderiv ℝ Φ) 0 (A u) (A u) = ‖u‖ ^ 2) :
    A ((-1 / ((Fintype.card ι : ℝ) + 2)) •
      ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ (Φ ∘ A))) 0
        (normalTangentOrthonormalBasis hg hb i) (normalTangentOrthonormalBasis hg hb j)
        (normalTangentOrthonormalBasis hg hb j)) • normalTangentOrthonormalBasis hg hb i) =
      tangentAnalyticVector f z g (normalTangentOrthonormalBasis hg hb) Q := by
  let K := gradientTangentSpace g
  let bt := normalTangentOrthonormalBasis hg hb
  let F := tangentNormalFunction hg hb f z
  let B := fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) 0
  let m : K →L[ℝ] ℝ := (toDual ℝ K) (tangentMixedVector f z g)
  let T : K →L[ℝ] K →L[ℝ] K →L[ℝ] ℝ :=
    (toDual ℝ K).toLinearIsometry.postcomp.toContinuousLinearMap.comp (tangentThirdOperator f z g)
  have hq : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hF : ContDiffAt ℝ 3 F 0 := tangentNormalFunction_contDiffAt hg hb hf
  have hDF : fderiv ℝ F 0 = ‖g‖ • ContinuousLinearMap.snd ℝ K ℝ :=
    (tangentNormalFunction_hasFDerivAt hg hb hgrad).fderiv
  have hH (u v : K) : fderiv ℝ (fderiv ℝ F) 0 (u, 0) (v, 0) = ⟪Q u, v⟫_ℝ := by
    rw [tangentNormalFunction_secondFDeriv hg hb (hf.of_le (by norm_num))]
    change fderiv ℝ (fderiv ℝ f) z u.val v.val = ⟪Q.toContinuousLinearMap u, v⟫_ℝ
    rw [hQ, tangentHessianOperator_inner]
  have hm (u : K) : m u = fderiv ℝ (fderiv ℝ F) 0 (u, 0) (0, 1) :=
    (tangentNormalFunction_mixedHessian hg hb (hf.of_le (by norm_num)) u).symm
  have hT (u v w : K) : T u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 (u, 0) (v, 0) (w, 0) := by
    change ⟪tangentThirdOperator f z g u v, w⟫_ℝ = _
    rw [tangentThirdOperator_inner, tangentNormalFunction_thirdFDeriv hg hb hf]
    simp only [tangentNormalFrame_apply, zero_smul, add_zero]
  have hB (u v w : K) : B u v w = T u v w / ‖g‖ -
      (⟪Q u, v⟫_ℝ * m w + ⟪Q u, w⟫_ℝ * m v + ⟪Q v, w⟫_ℝ * m u) / ‖g‖ ^ 2 := by
    have h := normalAligned_sectionPotential_thirdFDeriv hF hΦ hΦ0 hq hDF hDΦ he u v w
    simpa only [hH, ← hm, ← hT] using h
  have hnorm (u : K) : ⟪hessianOperator Φ 0 (A u), A u⟫_ℝ = ‖u‖ ^ 2 := by
    rw [hessianOperator_inner]
    exact hA u
  have hmetric (u v : K) : ⟪Q (A u), A v⟫_ℝ = ‖g‖ * ⟪u, v⟫_ℝ := by
    have h := normalizedOperator_inner (hessianOperator Φ 0)
      (hessianOperator_symmetric (hΦ.of_le (by norm_num))) A hnorm u v
    rw [hessianOperator_inner, hΦH, hH] at h
    exact ((div_eq_iff hq).mp h).trans (mul_comm _ _)
  have hvec := implicitCubic_centroid_vector Q A hq hmetric bt m B T hB
  have hTO : (toDual ℝ K).symm.toLinearIsometry.postcomp.toContinuousLinearMap.comp T =
      tangentThirdOperator f z g := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change (toDual ℝ K).symm ((toDual ℝ K) (tangentThirdOperator f z g u v)) = _
    simp
  rw [hTO] at hvec
  have hthird (i j : ι) : fderiv ℝ (fderiv ℝ (fderiv ℝ (Φ ∘ A))) 0 (bt i) (bt j) (bt j) =
      B (A (bt i)) (A (bt j)) (A (bt j)) := by
    have hc : ContDiffAt ℝ 3 Φ (A.toContinuousLinearMap 0) := by simpa using hΦ
    simpa [B] using thirdFDeriv_comp_continuousLinearMap A.toContinuousLinearMap hc (bt i) (bt j) (bt j)
  change A ((-1 / ((Fintype.card ι : ℝ) + 2)) •
    ∑ i, (∑ j, fderiv ℝ (fderiv ℝ (fderiv ℝ (Φ ∘ A))) 0 (bt i) (bt j) (bt j)) • bt i) = _
  simp only [hthird, map_smul]
  simpa [tangentAnalyticVector, m, K, bt] using hvec

end YAND
