import YAND.AffineGeometry.LevelNormalIndependence

open Filter Module Submodule
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The analytical affine-normal representative; its frame independence is proved below. -/
noncomputable def analyticAffineDirection (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) : E :=
  let b := Classical.choose (exists_normalAligned_orthonormalBasis hdim hg)
  orthonormalCoordinateFrame b (levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖)

/-- The level-set affine-normal line, identified with an actual local graph normal below. -/
noncomputable def levelAffineNormalLine (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) : Submodule ℝ E :=
  ℝ ∙ analyticAffineDirection f z g hdim hg

theorem analyticAffineDirection_eq_inFrame {f : E → ℝ} {z g : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0)
    (hH : (gradientTangentHessian f z g).Nondegenerate)
    (b : OrthonormalBasis (ι ⊕ Unit) ℝ E) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    analyticAffineDirection f z g hdim hg =
      orthonormalCoordinateFrame b (levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖) := by
  unfold analyticAffineDirection
  exact levelAffineDirection_frame_independent hf hgrad hg hH
    (Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg)) hb

theorem analyticAffineDirection_inner (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) :
    ⟪g, analyticAffineDirection f z g hdim hg⟫_ℝ = -‖g‖ := by
  unfold analyticAffineDirection
  rw [normalAligned_coordinate_inner hg
    (Classical.choose_spec (exists_normalAligned_orthonormalBasis hdim hg))]
  simp [levelAffineDirection]

theorem analyticAffineDirection_normalComponent (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) :
    ⟪‖g‖⁻¹ • g, analyticAffineDirection f z g hdim hg⟫_ℝ = -1 := by
  rw [real_inner_smul_left, analyticAffineDirection_inner]
  simp [norm_ne_zero_iff.mpr hg]

theorem levelAffineNormalLine_uniqueRepresentative (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0)
    (v : E) (hv : v ∈ levelAffineNormalLine f z g hdim hg) :
    ⟪‖g‖⁻¹ • g, v⟫_ℝ = -1 ↔ v = analyticAffineDirection f z g hdim hg := by
  constructor
  · intro hn
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
    rw [inner_smul_right, analyticAffineDirection_normalComponent] at hn
    have ha : a = 1 := by linarith
    simp [ha]
  · rintro rfl
    exact analyticAffineDirection_normalComponent f z g hdim hg

theorem analyticAffineDirection_smul_descent_iff (f : E → ℝ) (z g : E)
    (hdim : finrank ℝ E = Fintype.card ι + 1) (hg : g ≠ 0) (a : ℝ) :
    ⟪g, a • analyticAffineDirection f z g hdim hg⟫_ℝ < 0 ↔ 0 < a := by
  rw [inner_smul_right, analyticAffineDirection_inner]
  have hn := norm_pos_iff.mpr hg
  constructor <;> intro h <;> nlinarith

theorem levelAffineNormalLine_graphWitness {f : E → ℝ} {z g : E}
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0)
    (hH : (gradientTangentHessian f z g).Nondegenerate) :
    ∃ b : OrthonormalBasis (ι ⊕ Unit) ℝ E,
      b (Sum.inr ()) = ‖g‖⁻¹ • g ∧
      ∃ ψ : (ι → ℝ) → ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ 3 ψ 0 ∧ fderiv ℝ ψ 0 = 0 ∧
        (∀ᶠ y in 𝓝 z, f y = f z ↔
          ψ ((orthonormalCoordinateFrame b).symm (y - z)).1 =
            ((orthonormalCoordinateFrame b).symm (y - z)).2) ∧
        IsUnit (coordinateHessian ψ 0).det ∧
        analyticAffineDirection f z g hdim hg =
          (-(affineGraphScale (coordinateHessian ψ 0))⁻¹) •
            orthonormalCoordinateFrame b (graphAffineNormal ψ 0) ∧
        levelAffineNormalLine f z g hdim hg =
          ℝ ∙ orthonormalCoordinateFrame b (graphAffineNormal ψ 0) := by
  obtain ⟨b, hb, ψ, hz, hψ, hDψ, he, hA, hN, _⟩ := exists_normalAligned_levelGraph hdim hf hgrad hg hH
  have hd : analyticAffineDirection f z g hdim hg =
      (-(affineGraphScale (coordinateHessian ψ 0))⁻¹) •
        orthonormalCoordinateFrame b (graphAffineNormal ψ 0) := by
    rw [analyticAffineDirection_eq_inFrame hdim hf hgrad hg hH b hb, ← hN, map_smul]
  refine ⟨b, hb, ψ, hz, hψ, hDψ, he, hA, hd, ?_⟩
  unfold levelAffineNormalLine
  rw [hd, span_singleton_smul_eq]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero (affineGraphScale_pos hA).ne'))

end YAND
