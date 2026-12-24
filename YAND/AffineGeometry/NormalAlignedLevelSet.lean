import YAND.AffineGeometry.GradientTangent
import YAND.AffineGeometry.ImplicitGraphNormal

open Filter Module
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Construct the actual graph and analytical direction from an ambient gradient and restricted Hessian. -/
theorem exists_normalAligned_levelGraph
    (hdim : finrank ℝ E = Fintype.card ι + 1) {f : E → ℝ} {z g : E}
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0)
    (hH : (gradientTangentHessian f z g).Nondegenerate) :
    ∃ b : OrthonormalBasis (ι ⊕ Unit) ℝ E,
      b (Sum.inr ()) = ‖g‖⁻¹ • g ∧
      ∃ ψ : (ι → ℝ) → ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ 3 ψ 0 ∧ fderiv ℝ ψ 0 = 0 ∧
        (∀ᶠ y in 𝓝 z, f y = f z ↔
          ψ ((orthonormalCoordinateFrame b).symm (y - z)).1 =
            ((orthonormalCoordinateFrame b).symm (y - z)).2) ∧
        IsUnit (coordinateHessian ψ 0).det ∧
        (- (affineGraphScale (coordinateHessian ψ 0))⁻¹) • graphAffineNormal ψ 0 =
          levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖ ∧
        ⟪g, orthonormalCoordinateFrame b
          (levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖)⟫_ℝ = -‖g‖ := by
  obtain ⟨b, hb⟩ := exists_normalAligned_orthonormalBasis hdim hg
  have hF := normalCoordinateFunction_contDiffAt (b := b) hf
  have hDF := (normalCoordinateFunction_hasFDerivAt hgrad hg hb).fderiv
  have hHF := (normalCoordinateFunction_tangent_nondegenerate (hf.of_le (by norm_num)) hg hb).1 hH
  obtain ⟨ψ, hz, hψ, hDψ, _, hiff, hA, hn, _⟩ :=
    exists_normalAligned_graphAffineNormal hF (norm_pos_iff.mpr hg) hDF hHF
  refine ⟨b, hb, ψ, hz, hψ, hDψ, ?_, hA, hn, ?_⟩
  · have ht : Tendsto (fun y => (orthonormalCoordinateFrame b).symm (y - z)) (𝓝 z) (𝓝 0) := by
      have hc : ContinuousAt (fun y : E => (orthonormalCoordinateFrame b).symm (y - z)) z :=
        (orthonormalCoordinateFrame b).symm.continuousAt.comp (continuousAt_id.sub continuousAt_const)
      simpa using hc.tendsto
    filter_upwards [ht.eventually hiff] with y hy
    simpa [normalCoordinateFunction, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy
  · rw [normalAligned_coordinate_inner hg hb]
    simp [levelAffineDirection]

end YAND
