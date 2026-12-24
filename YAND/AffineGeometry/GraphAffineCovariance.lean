import YAND.AffineGeometry.PointwiseGerm
import YAND.AffineGeometry.CoorientedInitialField
import YAND.AffineGeometry.GraphOverlapCoordinates
import YAND.AffineGeometry.GraphParametricNormal

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two actual C³ graph germs defining the same transformed hypersurface have covariant normals. -/
theorem graphAffineNormal_covariant_of_overlap
    (A : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι → ℝ) × ℝ))
    {ψ χ : (ι → ℝ) → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ 0) (hχ : ContDiffAt ℝ 3 χ 0)
    (hψ0 : ψ 0 = 0) (hDψ : fderiv ℝ ψ 0 = 0) (hDχ : fderiv ℝ χ 0 = 0)
    (hHψ : IsUnit (coordinateHessian ψ 0).det) (hHχ : IsUnit (coordinateHessian χ 0).det)
    (hA : ∀ u : ι → ℝ, (A (u, 0)).2 = 0) (hc : 0 < (A (0, 1)).2)
    (he : ∀ᶠ u in 𝓝 (0 : ι → ℝ), χ (graphChangeParameter A ψ u) = (A (u, ψ u)).2) :
    ∃ c : ℝ, 0 < c ∧ A (graphAffineNormal ψ 0) = c • graphAffineNormal χ 0 := by
  let C := (graphCoordinateEmbedding (ι := ι)).symm.trans (A.trans graphCoordinateEmbedding)
  let φ := graphChangeParameter A ψ
  let J := graphUpperEquiv A hA
  let e : (ι ⊕ Unit) → ℝ := graphCoordinateEmbedding (0, 1)
  have hC (w : (ι → ℝ) × ℝ) : C (graphCoordinateEmbedding w) = graphCoordinateEmbedding (A w) := by
    change graphCoordinateEmbedding (A (graphCoordinateEmbedding.symm (graphCoordinateEmbedding w))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hφ0 : φ 0 = 0 := graphChangeParameter_zero A hψ0
  have hφ : ContDiffAt ℝ 3 φ 0 := graphChangeParameter_contDiffAt A hψ
  have hJ : fderiv ℝ φ 0 = J.toContinuousLinearMap :=
    graphChangeParameter_fderiv A (hψ.differentiableAt (by norm_num)) hDψ
  have hχφ : ContDiffAt ℝ 3 χ (φ 0) := by rw [hφ0]; exact hχ
  have hXχ := coordinateGraph_contDiffAt hχφ
  have hXψ := coordinateGraph_contDiffAt hψ
  let tψ := coordinateGraphTransversal (hψ.differentiableAt (by norm_num))
  let tχ := coordinateGraphTransversal (hχφ.differentiableAt (by norm_num))
  let t := tχ.pullbackParametrization (hXχ.differentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)) J hJ
  have hEq : (fun u => C (coordinateGraph ψ u) + 0) =ᶠ[𝓝 (0 : ι → ℝ)] coordinateGraph χ ∘ φ := by
    filter_upwards [he] with u hu
    change C (graphCoordinateEmbedding (u, ψ u)) + 0 = graphCoordinateEmbedding (φ u, χ (φ u))
    rw [hC, add_zero]
    congr 1
    exact Prod.ext rfl hu.symm
  let s := (tψ.ambientAffine C 0).congrLinear (hEq.fderiv_eq (𝕜 := ℝ))
  have ht : t.vector = e := rfl
  have hs : s.vector = C e := rfl
  have htH : IsUnit (parametricFundamentalMatrix t).det := by
    rw [parametricFundamentalMatrix_det_reparametrize (hXχ.of_le (by norm_num))
      (hφ.of_le (by norm_num)) J hJ tχ t rfl,
      coordinateGraph_fundamental (hχφ.of_le (by norm_num)), hφ0]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero 2 (continuousLinearEquiv_matrix_det_ne_zero J)) hHχ.ne_zero)
  have hM : fderiv ℝ (coordinateGraph χ ∘ φ) 0 =
      (fderiv ℝ (coordinateGraph χ) (φ 0)).comp J.toContinuousLinearMap := by
    rw [fderiv_comp 0 (hXχ.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num)), hJ]
  have hco : 0 < t.conormal s.vector := by
    rw [hs, tχ.conormal_reparametrize t J hM rfl]
    change 0 < tχ.conormal (C (graphCoordinateEmbedding (0, 1)))
    rw [hC, coordinateGraphTransversal_conormal]
    simp only [graphConormal_apply, hφ0, hDχ, _root_.zero_apply, sub_zero]
    exact hc
  have hInitial := parametricAffineNormal_cooriented_initial_at
    (hXχ.comp 0 hφ) (contDiffAt_const (c := e)) (contDiffAt_const (c := C e)) t s ht hs htH hco
  have hParam := parametricAffineNormal_reparametrize hXχ (contDiffAt_const (c := e)) hφ J hJ tχ
    (show tχ.vector = e from rfl)
    (by rw [parametricFundamentalField_eq tχ rfl,
      coordinateGraph_fundamental (hχφ.of_le (by norm_num)), hφ0]; exact hHχ)
  have hAmbient := parametricAffineNormal_ambientAffine hXψ (contDiffAt_const (c := e)) tψ
    (show tψ.vector = e from rfl)
    (by rw [parametricFundamentalField_eq tψ rfl,
      coordinateGraph_fundamental (hψ.of_le (by norm_num))]; exact hHψ) C 0
  have hGerm := parametricAffineNormal_congr_germ hEq
    (Filter.Eventually.of_forall (fun _ => (rfl : C e = C e)))
  have hN : affineAmbientFactor ι (LinearMap.toMatrix' C.toLinearMap).det •
      C (graphCoordinateEmbedding (graphAffineNormal ψ 0)) = graphCoordinateEmbedding (graphAffineNormal χ 0) := by
    rw [← coordinateGraph_affineNormal hψ]
    change _ • C (parametricAffineNormal (coordinateGraph ψ) (fun _ => e) 0) = _
    rw [← hAmbient]
    calc
      _ = parametricAffineNormal (coordinateGraph χ ∘ φ) (fun _ => C e) 0 := hGerm
      _ = parametricAffineNormal (coordinateGraph χ ∘ φ) (fun _ => e) 0 := hInitial
      _ = parametricAffineNormal (coordinateGraph χ) (fun _ => e) (φ 0) := hParam
      _ = graphCoordinateEmbedding (graphAffineNormal χ 0) := by rw [hφ0]; exact coordinateGraph_affineNormal hχ
  rw [hC, ← map_smul] at hN
  have hNP := graphCoordinateEmbedding.injective hN
  have hp := affineAmbientFactor_pos (ι := ι) (continuousLinearEquiv_matrix_det_ne_zero C)
  refine ⟨(affineAmbientFactor ι (LinearMap.toMatrix' C.toLinearMap).det)⁻¹, inv_pos.mpr hp, ?_⟩
  have hh := congrArg (fun w => (affineAmbientFactor ι (LinearMap.toMatrix' C.toLinearMap).det)⁻¹ • w) hNP
  simpa only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] using hh

end YAND
