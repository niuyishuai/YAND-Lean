import YAND.AffineGeometry.PointwiseInitialField
import YAND.AffineGeometry.PointwiseReparametrization
import YAND.AffineGeometry.GraphEmbedding

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Compatible initial fields give the same C³ point value, for either chart orientation. -/
theorem parametricAffineNormal_cooriented_initial_at
    {X ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x) (hζ : ContDiffAt ℝ 1 ζ x)
    (t s : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x) (hs : s.vector = ζ x)
    (hH : IsUnit (parametricFundamentalMatrix t).det) (ha : 0 < t.conormal s.vector) :
    parametricAffineNormal X ζ x = parametricAffineNormal X ξ x := by
  let A := t.equiv.symm.trans (graphCoordinateEmbedding (ι := ι))
  let tA := t.ambientAffine A 0
  let sA := s.ambientAffine A 0
  have htA : tA.vector = (A ∘ ξ) x := by change A t.vector = A (ξ x); rw [ht]
  have hsA : sA.vector = (A ∘ ζ) x := by change A s.vector = A (ζ x); rw [hs]
  have hFt : transversalFrameMatrix (fderiv ℝ (fun y => A (X y) + 0) x) tA.vector = 1 := by
    change transversalFrameMatrix (fderiv ℝ (fun y => A (X y) + 0) x) (A t.vector) = 1
    rw [fderiv_ambientAffine]
    ext i j
    cases j with
    | inl j =>
      change (graphCoordinateEmbedding (t.equiv.symm (fderiv ℝ X x (Pi.single j 1)))) i = _
      rw [t.inverse_tangent]
      cases i <;> simp [graphCoordinateEmbedding_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    | inr j =>
      cases j
      change (graphCoordinateEmbedding (t.equiv.symm t.vector)) i = _
      rw [t.inverse_vector]
      cases i <;> simp [graphCoordinateEmbedding_apply]
  have htpos : 0 < (transversalFrameMatrix (fderiv ℝ (fun y => A (X y) + 0) x) tA.vector).det := by
    rw [hFt, Matrix.det_one]; norm_num
  have hv : sA.vector = (t.conormal s.vector) • tA.vector +
      fderiv ℝ (fun y => A (X y) + 0) x (t.tangentProjection s.vector) := by
    change A s.vector = (t.conormal s.vector) • A t.vector +
      fderiv ℝ (fun y => A (X y) + 0) x (t.tangentProjection s.vector)
    rw [fderiv_ambientAffine]
    change A s.vector = (t.conormal s.vector) • A t.vector + A (fderiv ℝ X x (t.tangentProjection s.vector))
    rw [← map_smul, ← map_add]
    exact congrArg A ((t.decomposition s.vector).symm.trans (add_comm _ _))
  have hspos : 0 < (transversalFrameMatrix (fderiv ℝ (fun y => A (X y) + 0) x) sA.vector).det := by
    rw [hv, transversalFrameMatrix_det_change, hFt, Matrix.det_one, mul_one]
    exact ha
  have htH : IsUnit (parametricFundamentalMatrix tA).det := by
    rw [parametricFundamentalMatrix_ambientAffine t A 0 tA rfl]; exact hH
  have hsH := (transversal_change_data tA sA htH htpos hspos).2
  rw [parametricFundamentalMatrix_ambientAffine s A 0 sA rfl] at hsH
  have htHF : IsUnit (parametricFundamentalField X ξ x).det := by
    rw [parametricFundamentalField_eq t ht]; exact hH
  have hsHF : IsUnit (parametricFundamentalField X ζ x).det := by
    rw [parametricFundamentalField_eq s hs]; exact hsH
  have hXA : ContDiffAt ℝ 3 (fun y => A (X y) + 0) x :=
    (A.contDiff.contDiffAt.comp x hX).add contDiffAt_const
  have hξA : ContDiffAt ℝ 1 (A ∘ ξ) x := A.contDiff.contDiffAt.comp x hξ
  have hζA : ContDiffAt ℝ 1 (A ∘ ζ) x := A.contDiff.contDiffAt.comp x hζ
  have he := parametricAffineNormal_initialField_independent_at hXA hξA hζA tA sA htA hsA htH htpos hspos
  rw [parametricAffineNormal_ambientAffine hX hζ s hs hsHF A 0,
    parametricAffineNormal_ambientAffine hX hξ t ht htHF A 0] at he
  have hc := affineAmbientFactor_pos (ι := ι) (continuousLinearEquiv_matrix_det_ne_zero A)
  apply A.injective
  have hh := congrArg (fun v => (affineAmbientFactor ι (LinearMap.toMatrix' A.toLinearMap).det)⁻¹ • v) he
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hh

end YAND
