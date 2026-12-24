import YAND

open Filter Matrix
open scoped Topology ContDiff
namespace GraphCoordinatesValidation
open YAND

theorem pointwiseCubicCovariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ} (J : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (hψ : ContDiffAt ℝ 3 ψ (J x)) (hH : IsUnit (coordinateHessian ψ (J x)).det)
    (hJ : |(LinearMap.toMatrix' J.toLinearMap).det| = 1) :
    graphAffineNormal (ψ ∘ J) x =
      (J.symm (graphAffineNormal ψ (J x)).1, (graphAffineNormal ψ (J x)).2) :=
  graphAffineNormal_comp_volumePreserving J hψ hH hJ

theorem reversedTangentialOrientation {ψ : (Fin 1 → ℝ) → ℝ}
    (hψ : ContDiffAt ℝ 3 ψ 0) (hH : IsUnit (coordinateHessian ψ 0).det) :
    graphAffineNormal (ψ ∘ fun x => -x) 0 = (-(graphAffineNormal ψ 0).1, (graphAffineNormal ψ 0).2) := by
  let J : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) := ContinuousLinearEquiv.neg ℝ
  have hJ : |(LinearMap.toMatrix' J.toLinearMap).det| = 1 := by
    rw [Matrix.det_fin_one]
    change |-((Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0)| = 1
    norm_num
  simpa [J, Function.comp_def, Pi.neg_apply] using graphAffineNormal_comp_volumePreserving (ψ := ψ) (x := 0) J (by simpa [J] using hψ)
    (by simpa [J] using hH) hJ

theorem localGraphIndependence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ χ : (ι → ℝ) → ℝ} {x : ι → ℝ} (he : ψ =ᶠ[𝓝 x] χ) :
    graphAffineNormal ψ x = graphAffineNormal χ x :=
  graphAffineNormal_congr_of_eventuallyEq he

#print axioms pointwiseCubicCovariance
#print axioms reversedTangentialOrientation
#print axioms localGraphIndependence
end GraphCoordinatesValidation
