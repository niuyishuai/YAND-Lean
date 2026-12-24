import YAND.AffineGeometry.SliceCentroid
import YAND.Analysis.HigherLinearPullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Module Set Submodule
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Normal coordinates whose first factor is the actual gradient tangent space. -/
def tangentNormalFrame {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    (gradientTangentSpace g × ℝ) ≃L[ℝ] E :=
  (((normalTangentCoordinates hg hb).symm).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (orthonormalCoordinateFrame b)

theorem tangentNormalFrame_apply {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (u : gradientTangentSpace g) (t : ℝ) :
    tangentNormalFrame hg hb (u, t) = (u : E) + t • (‖g‖⁻¹ • g) := by
  let T := normalTangentCoordinates hg hb
  change orthonormalCoordinateFrame b (T.symm u, t) = _
  have hu : orthonormalCoordinateFrame b (T.symm u, 0) = u.val := by
    rw [← normalTangentCoordinates_apply hg hb]
    exact congrArg Subtype.val (T.apply_symm_apply u)
  rw [orthonormalCoordinateFrame_apply] at hu ⊢
  simpa [hb] using congrArg (fun v : E => v + t • (‖g‖⁻¹ • g)) hu

theorem tangentNormalFrame_inner {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (p : gradientTangentSpace g × ℝ) :
    ⟪g, tangentNormalFrame hg hb p⟫_ℝ = ‖g‖ * p.2 := by
  exact normalAligned_coordinate_inner hg hb _

def tangentNormalFunction {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (f : E → ℝ) (z : E) :
    gradientTangentSpace g × ℝ → ℝ := fun p => f (z + tangentNormalFrame hg hb p)

theorem tangentNormalFunction_contDiffAt {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    {n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (tangentNormalFunction hg hb f z) 0 := by
  exact (by simpa using hf : ContDiffAt ℝ n f (z + tangentNormalFrame hg hb 0)).comp 0
    (contDiffAt_const.add (tangentNormalFrame hg hb).contDiff.contDiffAt)

theorem tangentNormalFunction_hasFDerivAt {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hgrad : HasFDerivAt f (innerSL ℝ g) z) :
    HasFDerivAt (tangentNormalFunction hg hb f z)
      (‖g‖ • ContinuousLinearMap.snd ℝ (gradientTangentSpace g) ℝ) 0 := by
  have hc := (tangentNormalFrame hg hb).hasFDerivAt (x := 0)
  have hf : HasFDerivAt f (innerSL ℝ g) (z + tangentNormalFrame hg hb 0) := by
    simpa using hgrad
  have h := hf.comp 0 (hc.const_add z)
  have he : (innerSL ℝ g).comp (tangentNormalFrame hg hb).toContinuousLinearMap =
      ‖g‖ • ContinuousLinearMap.snd ℝ (gradientTangentSpace g) ℝ := by
    apply ContinuousLinearMap.ext
    exact tangentNormalFrame_inner hg hb
  rwa [he] at h

theorem tangentNormalFunction_secondFDeriv {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (u v : gradientTangentSpace g) :
    fderiv ℝ (fderiv ℝ (tangentNormalFunction hg hb f z)) 0 (u, 0) (v, 0) =
      gradientTangentHessian f z g u v := by
  let φ : gradientTangentSpace g × ℝ → E := fun p => z + tangentNormalFrame hg hb p
  have hd (p) : fderiv ℝ φ p = (tangentNormalFrame hg hb).toContinuousLinearMap :=
    ((tangentNormalFrame hg hb).hasFDerivAt.const_add z).fderiv
  have hdd : fderiv ℝ (fderiv ℝ φ) 0 = 0 := by
    rw [show fderiv ℝ φ = fun _ => (tangentNormalFrame hg hb).toContinuousLinearMap from funext hd]
    simp
  have hc : ContDiffAt ℝ 2 φ 0 := contDiffAt_const.add (tangentNormalFrame hg hb).contDiff.contDiffAt
  have hfc : ContDiffAt ℝ 2 f (φ 0) := by simpa [φ] using hf
  change fderiv ℝ (fderiv ℝ (f ∘ φ)) 0 (u, 0) (v, 0) = _
  rw [secondFDeriv_fun_comp hfc hc, hd, hdd]
  simp [φ, tangentNormalFrame_apply, gradientTangentHessian]

theorem tangentNormalFrame_negativeHeight {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g)
    (u : gradientTangentSpace g) (h : ℝ) :
    tangentNormalFrame hg hb (u, -h) = sliceNormalOffset g (-‖g‖ * h) + (u : E) := by
  rw [tangentNormalFrame_apply, sliceNormalOffset, smul_smul]
  have he : -h * ‖g‖⁻¹ = -‖g‖ * h / ‖g‖ ^ 2 := by
    field_simp
  rw [he, add_comm]

theorem tangentSublevelSlice_eq_normalSection {g : E} {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (f : E → ℝ) (z : E) (h : ℝ) :
    tangentSublevelSlice f z g (-‖g‖ * h) =
      {u : gradientTangentSpace g | tangentNormalFunction hg hb f z (u, -h) ≤
        tangentNormalFunction hg hb f z 0} := by
  ext u
  simp [tangentSublevelSlice, tangentNormalFunction, tangentNormalFrame_negativeHeight, add_assoc]

end YAND
