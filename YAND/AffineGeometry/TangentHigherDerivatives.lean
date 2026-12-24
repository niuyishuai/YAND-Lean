import YAND.AffineGeometry.TangentNormalFrame
import YAND.AffineGeometry.HigherNormalCoordinates
import YAND.AffineGeometry.TangentAnalyticVector
import YAND.Analysis.HigherLinearPullback

noncomputable section
open Module InnerProductSpace
open scoped InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem tangentNormalFunction_secondFDeriv_apply {g : E}
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (p r : gradientTangentSpace g × ℝ) :
    fderiv ℝ (fderiv ℝ (tangentNormalFunction hg hb f z)) 0 p r =
      fderiv ℝ (fderiv ℝ f) z (tangentNormalFrame hg hb p) (tangentNormalFrame hg hb r) := by
  let L := ((normalTangentCoordinates hg hb).symm).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hc : ContDiffAt ℝ 2 (normalCoordinateFunction b f z) (L.toContinuousLinearMap 0) := by
    simpa using normalCoordinateFunction_contDiffAt (b := b) hf
  change fderiv ℝ (fderiv ℝ (normalCoordinateFunction b f z ∘ L.toContinuousLinearMap)) 0 p r = _
  rw [secondFDeriv_comp_continuousLinearMap L.toContinuousLinearMap hc, map_zero]
  exact normalCoordinateFunction_secondFDeriv (b := b) hf (L p) (L r)

theorem tangentNormalFunction_thirdFDeriv {g : E}
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 3 f z) (p r s : gradientTangentSpace g × ℝ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (tangentNormalFunction hg hb f z))) 0 p r s =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (tangentNormalFrame hg hb p)
        (tangentNormalFrame hg hb r) (tangentNormalFrame hg hb s) := by
  let L := ((normalTangentCoordinates hg hb).symm).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hc : ContDiffAt ℝ 3 (normalCoordinateFunction b f z) (L.toContinuousLinearMap 0) := by
    simpa using normalCoordinateFunction_contDiffAt (b := b) hf
  change fderiv ℝ (fderiv ℝ (fderiv ℝ
    (normalCoordinateFunction b f z ∘ L.toContinuousLinearMap))) 0 p r s = _
  rw [thirdFDeriv_comp_continuousLinearMap L.toContinuousLinearMap hc, map_zero]
  exact normalCoordinateFunction_thirdFDeriv (b := b) hf (L p) (L r) (L s)

variable [FiniteDimensional ℝ E]

theorem tangentNormalFunction_mixedHessian {g : E}
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (u : gradientTangentSpace g) :
    fderiv ℝ (fderiv ℝ (tangentNormalFunction hg hb f z)) 0 (u, 0) (0, 1) =
      ⟪tangentMixedVector f z g, u⟫_ℝ := by
  rw [tangentNormalFunction_secondFDeriv_apply hg hb hf]
  simp only [tangentNormalFrame_apply, zero_smul, add_zero, Submodule.coe_zero, one_smul, zero_add]
  change _ = ⟪(gradientTangentSpace g).orthogonalProjectionOnto
    (hessianOperator f z (‖g‖⁻¹ • g)), u⟫_ℝ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hessianOperator_inner]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

end YAND
