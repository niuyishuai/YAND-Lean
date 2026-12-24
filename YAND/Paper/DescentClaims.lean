import YAND.AffineGeometry.LevelNormalDirection

open Filter Module Submodule
open scoped Topology InnerProductSpace ContDiff
namespace YAND.Paper

/-- Theorem 4.1, including the actual local graph and frame independence of the normal line. -/
def AffineNormalDescentClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (hdim : finrank ℝ E = Fintype.card ι + 1) (f : E → ℝ) (z g : E),
    ContDiffAt ℝ 3 f z → HasFDerivAt f (innerSL ℝ g) z →
    ∀ hg : g ≠ 0, (gradientTangentHessian f z g).Nondegenerate →
    let d := analyticAffineDirection f z g hdim hg
    let L := levelAffineNormalLine f z g hdim hg
    (∀ b : OrthonormalBasis (ι ⊕ Unit) ℝ E, b (Sum.inr ()) = ‖g‖⁻¹ • g →
      d = orthonormalCoordinateFrame b (levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖)) ∧
    (∃ b : OrthonormalBasis (ι ⊕ Unit) ℝ E, b (Sum.inr ()) = ‖g‖⁻¹ • g ∧
      ∃ ψ : (ι → ℝ) → ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ 3 ψ 0 ∧ fderiv ℝ ψ 0 = 0 ∧
        (∀ᶠ y in 𝓝 z, f y = f z ↔
          ψ ((orthonormalCoordinateFrame b).symm (y - z)).1 =
            ((orthonormalCoordinateFrame b).symm (y - z)).2) ∧
        IsUnit (coordinateHessian ψ 0).det ∧
        d = (-(affineGraphScale (coordinateHessian ψ 0))⁻¹) •
          orthonormalCoordinateFrame b (graphAffineNormal ψ 0) ∧
        L = ℝ ∙ orthonormalCoordinateFrame b (graphAffineNormal ψ 0)) ∧
    d ∈ L ∧ ⟪‖g‖⁻¹ • g, d⟫_ℝ = -1 ∧ ⟪g, d⟫_ℝ = -‖g‖ ∧ ⟪g, d⟫_ℝ < 0 ∧
    (∀ v ∈ L, ⟪‖g‖⁻¹ • g, v⟫_ℝ = -1 ↔ v = d) ∧
    ∀ a : ℝ, ⟪g, a • d⟫_ℝ < 0 ↔ 0 < a

end YAND.Paper
