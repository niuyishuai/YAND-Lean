import YAND.AffineGeometry.GraphNormal
import YAND.AffineGeometry.SecondDerivativeChain

open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem secondFDeriv_comp_linearEquiv {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hψ : ContDiffAt ℝ 2 ψ (J x)) (u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (ψ ∘ J)) x u v = fderiv ℝ (fderiv ℝ ψ) (J x) (J u) (J v) := by
  have hdd : fderiv ℝ (fderiv ℝ J) x = 0 := by
    rw [show fderiv ℝ J = (fun _ => J.toContinuousLinearMap) from funext (fun _ => J.fderiv)]
    simp
  rw [secondFDeriv_fun_comp hψ J.contDiff.contDiffAt u v, J.fderiv, hdd]
  simp

theorem coordinateHessian_comp_linearEquiv {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hψ : ContDiffAt ℝ 2 ψ (J x)) :
    coordinateHessian (ψ ∘ J) x = (LinearMap.toMatrix' J.toLinearMap)ᵀ *
      coordinateHessian ψ (J x) * LinearMap.toMatrix' J.toLinearMap := by
  let B := (fderiv ℝ (fderiv ℝ ψ) (J x)).toBilinForm
  have he : (fderiv ℝ (fderiv ℝ (ψ ∘ J)) x).toBilinForm = B.comp J.toLinearMap J.toLinearMap := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    exact secondFDeriv_comp_linearEquiv J hψ u v
  change LinearMap.BilinForm.toMatrix' ((fderiv ℝ (fderiv ℝ (ψ ∘ J)) x).toBilinForm) =
    (LinearMap.toMatrix' J.toLinearMap)ᵀ * LinearMap.BilinForm.toMatrix' B * LinearMap.toMatrix' J.toLinearMap
  rw [he, LinearMap.BilinForm.toMatrix'_comp]

theorem coordinateHessian_det_comp_volumePreserving {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hψ : ContDiffAt ℝ 2 ψ (J x))
    (hJ : |(LinearMap.toMatrix' J.toLinearMap).det| = 1) :
    (coordinateHessian (ψ ∘ J) x).det = (coordinateHessian ψ (J x)).det := by
  have hs : (LinearMap.toMatrix' J.toLinearMap).det ^ 2 = 1 := by
    nlinarith [sq_abs (LinearMap.toMatrix' J.toLinearMap).det]
  rw [coordinateHessian_comp_linearEquiv J hψ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  nlinarith [congrArg (fun c => c * (coordinateHessian ψ (J x)).det) hs]

theorem graphScale_comp_volumePreserving {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hψ : ContDiffAt ℝ 2 ψ (J x))
    (hJ : |(LinearMap.toMatrix' J.toLinearMap).det| = 1) :
    affineGraphScale (coordinateHessian (ψ ∘ J) x) = affineGraphScale (coordinateHessian ψ (J x)) := by
  unfold affineGraphScale
  rw [coordinateHessian_det_comp_volumePreserving J hψ hJ]

theorem graphScale_fderiv_comp_volumePreserving {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hψ : ContDiffAt ℝ 3 ψ (J x))
    (hJ : |(LinearMap.toMatrix' J.toLinearMap).det| = 1) (u : ι → ℝ) :
    fderiv ℝ (fun y => affineGraphScale (coordinateHessian (ψ ∘ J) y)) x u =
      fderiv ℝ (fun y => affineGraphScale (coordinateHessian ψ y)) (J x) (J u) := by
  have he : (fun y => affineGraphScale (coordinateHessian (ψ ∘ J) y)) =ᶠ[𝓝 x]
      ((fun y => affineGraphScale (coordinateHessian ψ y)) ∘ J) := by
    filter_upwards [J.continuousAt.eventually (hψ.eventually (by norm_num))] with y hy
    exact graphScale_comp_volumePreserving J (hy.of_le (by norm_num)) hJ
  rw [he.fderiv_eq, J.comp_right_fderiv]
  rfl

/-- The genuine C³ pointwise graph normal is covariant under both orientations of unit-volume tangential coordinates. -/
theorem graphAffineNormal_comp_volumePreserving {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (hψ : ContDiffAt ℝ 3 ψ (J x))
    (hA : IsUnit (coordinateHessian ψ (J x)).det)
    (hJ : |(LinearMap.toMatrix' J.toLinearMap).det| = 1) :
    graphAffineNormal (ψ ∘ J) x =
      (J.symm (graphAffineNormal ψ (J x)).1, (graphAffineNormal ψ (J x)).2) := by
  have h2 : ContDiffAt ℝ 2 ψ (J x) := hψ.of_le (by norm_num)
  have hA' : IsUnit (coordinateHessian (ψ ∘ J) x).det := by
    rwa [coordinateHessian_det_comp_volumePreserving J h2 hJ]
  let ξ : (ι → ℝ) × ℝ := (J.symm (graphAffineNormal ψ (J x)).1, (graphAffineNormal ψ (J x)).2)
  have hc : graphConormal (fderiv ℝ (ψ ∘ J) x) ξ = affineGraphScale (coordinateHessian ψ (J x)) := by
    rw [graphConormal_apply, J.comp_right_fderiv]
    change (graphAffineNormal ψ (J x)).2 - fderiv ℝ ψ (J x) (J (J.symm (graphAffineNormal ψ (J x)).1)) = _
    rw [J.apply_symm_apply]
    exact graphAffineNormal_conormal ψ (J x)
  symm
  apply graphAffineNormal_unique_of_correction hA' ξ
  · rw [hc]
    exact affineGraphScale_pos hA
  · rw [hc, ← graphScale_comp_volumePreserving J h2 hJ]
    exact affineGraphScale_volume hA'
  · intro u
    rw [graphScale_fderiv_comp_volumePreserving J hψ hJ,
      secondFDeriv_comp_linearEquiv J h2]
    change _ + fderiv ℝ (fderiv ℝ ψ) (J x) (J u) (J (J.symm (graphAffineNormal ψ (J x)).1)) = 0
    rw [J.apply_symm_apply]
    exact graphAffineNormal_correction hA (J u)

theorem graphAffineNormal_congr_of_eventuallyEq {ψ χ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (he : ψ =ᶠ[𝓝 x] χ) : graphAffineNormal ψ x = graphAffineNormal χ x := by
  have hH : coordinateHessian ψ =ᶠ[𝓝 x] coordinateHessian χ := by
    filter_upwards [(he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)] with y hy
    ext i j
    exact congrArg (fun L => L (Pi.single i 1) (Pi.single j 1)) hy
  have ha := hH.fun_comp affineGraphScale
  simp only [Function.comp_def] at ha
  unfold graphAffineNormal graphScaleDifferential
  rw [hH.eq_of_nhds, he.fderiv_eq, ha.fderiv_eq (𝕜 := ℝ)]

end YAND
