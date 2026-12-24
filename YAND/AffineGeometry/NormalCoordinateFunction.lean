import YAND.AffineGeometry.OrthonormalFrame
import YAND.AffineGeometry.ImplicitGraph
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pullback about the actual base point into a normal-aligned orthonormal frame. -/
noncomputable def normalCoordinateFunction (b : OrthonormalBasis (ι ⊕ Unit) ℝ E)
    (f : E → ℝ) (z : E) : (ι → ℝ) × ℝ → ℝ :=
  fun w => f (z + orthonormalCoordinateFrame b w)

theorem normalCoordinateFunction_contDiffAt {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {z : E} {n : ℕ∞ω} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (normalCoordinateFunction b f z) 0 := by
  have hc : ContDiffAt ℝ n (fun w => z + orthonormalCoordinateFrame b w) 0 :=
    contDiffAt_const.add (orthonormalCoordinateFrame b).contDiff.contDiffAt
  exact (by simpa using hf : ContDiffAt ℝ n f (z + orthonormalCoordinateFrame b 0)).comp 0 hc

theorem normalCoordinateFunction_hasFDerivAt {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {z g : E} (hf : HasFDerivAt f (innerSL ℝ g) z)
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    HasFDerivAt (normalCoordinateFunction b f z)
      (‖g‖ • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ) 0 := by
  have hc : HasFDerivAt (fun w => z + orthonormalCoordinateFrame b w)
      (orthonormalCoordinateFrame b).toContinuousLinearMap 0 := by
    exact (orthonormalCoordinateFrame b).hasFDerivAt.const_add z
  have hfc : HasFDerivAt f (innerSL ℝ g) (z + orthonormalCoordinateFrame b 0) := by
    simpa using hf
  have he : (innerSL ℝ g).comp (orthonormalCoordinateFrame b).toContinuousLinearMap =
      ‖g‖ • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ := by
    apply ContinuousLinearMap.ext
    intro w
    exact normalAligned_coordinate_inner hg hb w
  exact he ▸ hfc.comp 0 hc

theorem normalAligned_coordinate_tangent_iff {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (w : (ι → ℝ) × ℝ) :
    ⟪g, orthonormalCoordinateFrame b w⟫_ℝ = 0 ↔ w.2 = 0 := by
  rw [normalAligned_coordinate_inner hg hb, mul_eq_zero]
  simp [norm_ne_zero_iff.mpr hg]

theorem normalCoordinateFunction_secondFDeriv {b : OrthonormalBasis (ι ⊕ Unit) ℝ E}
    {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (u v : (ι → ℝ) × ℝ) :
    fderiv ℝ (fderiv ℝ (normalCoordinateFunction b f z)) 0 u v =
      fderiv ℝ (fderiv ℝ f) z (orthonormalCoordinateFrame b u) (orthonormalCoordinateFrame b v) := by
  let φ : (ι → ℝ) × ℝ → E := fun w => z + orthonormalCoordinateFrame b w
  have hd (w : (ι → ℝ) × ℝ) : fderiv ℝ φ w = (orthonormalCoordinateFrame b).toContinuousLinearMap :=
    ((orthonormalCoordinateFrame b).hasFDerivAt.const_add z).fderiv
  have hdd : fderiv ℝ (fderiv ℝ φ) 0 = 0 := by
    rw [show fderiv ℝ φ = (fun _ => (orthonormalCoordinateFrame b).toContinuousLinearMap) from funext hd]
    simp
  have hc : ContDiffAt ℝ 2 φ 0 := contDiffAt_const.add (orthonormalCoordinateFrame b).contDiff.contDiffAt
  have hfc : ContDiffAt ℝ 2 f (φ 0) := by simpa [φ] using hf
  change fderiv ℝ (fderiv ℝ (f ∘ φ)) 0 u v = _
  rw [secondFDeriv_fun_comp hfc hc u v, hd, hdd]
  simp [φ]

end YAND
