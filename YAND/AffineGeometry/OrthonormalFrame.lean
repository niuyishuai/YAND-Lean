import Mathlib.Analysis.InnerProductSpace.PiL2
import YAND.AffineGeometry.GraphDifferential

open Module Matrix
open scoped InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq ι] in
/-- Extend the actual unit gradient to a normal-aligned orthonormal basis. -/
theorem exists_normalAligned_orthonormalBasis
    (hdim : finrank ℝ E = Fintype.card ι + 1) {g : E} (hg : g ≠ 0) :
    ∃ b : OrthonormalBasis (ι ⊕ Unit) ℝ E, b (Sum.inr ()) = ‖g‖⁻¹ • g := by
  let v : ι ⊕ Unit → E := fun _ => ‖g‖⁻¹ • g
  have hn : ‖‖g‖⁻¹ • g‖ = 1 := by
    simp [norm_smul, norm_ne_zero_iff.mpr hg]
  have hv : Orthonormal ℝ (({Sum.inr ()} : Set (ι ⊕ Unit)).domRestrict v) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hn
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simpa using hdim)
  exact ⟨b, hb _ (by simp)⟩

/-- Ordinary real coordinate topology, with an orthonormal ambient basis. -/
noncomputable def orthonormalCoordinateFrame (b : OrthonormalBasis (ι ⊕ Unit) ℝ E) :
    ((ι → ℝ) × ℝ) ≃L[ℝ] E :=
  (((LinearEquiv.refl ℝ (ι → ℝ)).prodCongr (LinearEquiv.funUnique Unit ℝ ℝ).symm).trans
    ((LinearEquiv.sumArrowLequivProdArrow ι Unit ℝ ℝ).symm.trans b.toBasis.equivFun.symm)).toContinuousLinearEquiv

omit [DecidableEq ι] [FiniteDimensional ℝ E]

theorem orthonormalCoordinateFrame_apply (b : OrthonormalBasis (ι ⊕ Unit) ℝ E)
    (w : (ι → ℝ) × ℝ) :
    orthonormalCoordinateFrame b w = (∑ i, w.1 i • b (Sum.inl i)) + w.2 • b (Sum.inr ()) := by
  change b.toBasis.equivFun.symm (Sum.elim w.1 (fun _ : Unit => w.2)) = _
  rw [b.toBasis.equivFun_symm_apply]
  simp

theorem orthonormalCoordinateFrame_inner (b : OrthonormalBasis (ι ⊕ Unit) ℝ E)
    (v w : (ι → ℝ) × ℝ) :
    ⟪orthonormalCoordinateFrame b v, orthonormalCoordinateFrame b w⟫_ℝ =
      v.1 ⬝ᵥ w.1 + v.2 * w.2 := by
  classical
  simp [orthonormalCoordinateFrame_apply, inner_add_left, inner_add_right, sum_inner,
    inner_sum, real_inner_smul_left, inner_smul_right, b.inner_eq_ite, dotProduct, mul_comm]

theorem orthonormalCoordinateFrame_normal (b : OrthonormalBasis (ι ⊕ Unit) ℝ E) :
    orthonormalCoordinateFrame b (0, 1) = b (Sum.inr ()) := by
  simp [orthonormalCoordinateFrame_apply]

theorem normalAligned_coordinate_inner {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {g : E}
    (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) (w : (ι → ℝ) × ℝ) :
    ⟪g, orthonormalCoordinateFrame b w⟫_ℝ = ‖g‖ * w.2 := by
  have he : g = ‖g‖ • orthonormalCoordinateFrame b (0, 1) := by
    rw [orthonormalCoordinateFrame_normal, hb, smul_smul]
    simp [norm_ne_zero_iff.mpr hg]
  nth_rw 1 [he]
  rw [real_inner_smul_left, orthonormalCoordinateFrame_inner]
  simp

end YAND
