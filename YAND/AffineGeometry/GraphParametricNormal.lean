import YAND.AffineGeometry.GraphEmbedding
import YAND.AffineGeometry.GraphNormal
import YAND.AffineGeometry.ParametricNormal
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coordinateGraph_scale {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    parametricScaleField (coordinateGraph ψ) (fun _ => graphCoordinateEmbedding (0, 1)) x =
      affineGraphScale (coordinateHessian ψ x) := by
  let t := coordinateGraphTransversal (hψ.differentiableAt (by norm_num))
  have ht : t.vector = graphCoordinateEmbedding (0, 1) := rfl
  unfold parametricScaleField
  rw [parametricFundamentalField_eq t ht, ← ht, coordinateGraphTransversal_det,
    coordinateGraph_fundamental hψ, affineTransversalScale_one]

theorem coordinateGraph_scaleDifferential {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    parametricScaleDifferential (coordinateGraph ψ) (fun _ => graphCoordinateEmbedding (0, 1)) x =
      graphScaleDifferential ψ x := by
  have he : parametricScaleField (coordinateGraph ψ) (fun _ => graphCoordinateEmbedding (0, 1)) =ᶠ[𝓝 x]
      fun y => affineGraphScale (coordinateHessian ψ y) := by
    filter_upwards [hψ.eventually (by norm_num)] with y hy
    exact coordinateGraph_scale (hy.of_le (by norm_num))
  ext i
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ))

theorem coordinateGraph_affineNormal {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ x) :
    parametricAffineNormal (coordinateGraph ψ) (fun _ => graphCoordinateEmbedding (0, 1)) x =
      graphCoordinateEmbedding (graphAffineNormal ψ x) := by
  have h2 : ContDiffAt ℝ 2 ψ x := hψ.of_le (by norm_num)
  let t := coordinateGraphTransversal (hψ.differentiableAt (by norm_num))
  have ht : t.vector = graphCoordinateEmbedding (0, 1) := rfl
  have hH : parametricFundamentalField (coordinateGraph ψ) (fun _ => graphCoordinateEmbedding (0, 1)) x =
      coordinateHessian ψ x := by
    rw [parametricFundamentalField_eq t ht]
    exact coordinateGraph_fundamental h2
  have hτ : parametricConnectionField (coordinateGraph ψ) (fun _ => graphCoordinateEmbedding (0, 1)) x = 0 := by
    ext i
    simp [parametricConnectionField, parametricConormal]
  unfold parametricAffineNormal parametricCorrectionField
  rw [hH, coordinateGraph_scale h2, coordinateGraph_scaleDifferential hψ, hτ,
    smul_zero, add_zero, coordinateGraph_fderiv (hψ.differentiableAt (by norm_num))]
  change _ + graphCoordinateEmbedding (graphTangent (fderiv ℝ ψ x)
    (-((coordinateHessian ψ x)⁻¹ *ᵥ graphScaleDifferential ψ x))) = _
  rw [← map_smul, ← map_add]
  congr 1
  apply Prod.ext <;> simp [graphAffineNormal]

end YAND
