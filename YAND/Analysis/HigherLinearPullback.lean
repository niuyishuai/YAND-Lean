import YAND.AffineGeometry.ThirdDerivativeChain

noncomputable section
open scoped ContDiff
namespace YAND
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Actual second derivative under a continuous linear coordinate map. -/
theorem secondFDeriv_comp_continuousLinearMap (A : E →L[ℝ] F) {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (A x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ A)) x u v =
      fderiv ℝ (fderiv ℝ f) (A x) (A u) (A v) := by
  have hdd : fderiv ℝ (fderiv ℝ A) x = 0 := by
    rw [show fderiv ℝ A = (fun _ => A) from funext (fun _ => A.fderiv)]
    simp
  rw [secondFDeriv_fun_comp hf A.contDiff.contDiffAt u v, A.fderiv, hdd]
  simp

/-- Actual third derivative under the same linear coordinates, with all three slots preserved. -/
theorem thirdFDeriv_comp_continuousLinearMap (A : E →L[ℝ] F) {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 3 f (A x)) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (f ∘ A))) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (A x) (A u) (A v) (A w) := by
  have hd : fderiv ℝ A = (fun _ => A) := funext (fun _ => A.fderiv)
  have hdd : fderiv ℝ (fderiv ℝ A) = (fun _ => 0) := by rw [hd]; funext y; simp
  rw [thirdFDeriv_fun_comp hf A.contDiff.contDiffAt u v w, A.fderiv, hdd]
  simp

end YAND
