import YAND.AffineGeometry.ImplicitGraphThird

noncomputable section
open Filter
open scoped Topology ContDiff
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual positive section potential has all three mixed Hessian corrections. -/
theorem normalAligned_sectionPotential_thirdFDeriv {F : E × ℝ → ℝ} {Φ : E → ℝ} {q : ℝ}
    (hF : ContDiffAt ℝ 3 F 0) (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = 0)
    (hq : q ≠ 0) (hDF : fderiv ℝ F 0 = q • ContinuousLinearMap.snd ℝ E ℝ)
    (hDΦ : fderiv ℝ Φ 0 = 0) (he : ∀ᶠ u in 𝓝 0, F (u, -Φ u) = F 0)
    (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) 0 u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 (u, 0) (v, 0) (w, 0) / q -
      (fderiv ℝ (fderiv ℝ F) 0 (u, 0) (v, 0) * fderiv ℝ (fderiv ℝ F) 0 (w, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ F) 0 (u, 0) (w, 0) * fderiv ℝ (fderiv ℝ F) 0 (v, 0) (0, 1) +
       fderiv ℝ (fderiv ℝ F) 0 (v, 0) (w, 0) * fderiv ℝ (fderiv ℝ F) 0 (u, 0) (0, 1)) / q ^ 2 := by
  let ψ : E → ℝ := fun x => -Φ x
  have hψ : ContDiffAt ℝ 3 ψ 0 := hΦ.neg
  have hψ0 : ψ 0 = 0 := by simp [ψ, hΦ0]
  have hψD : fderiv ℝ ψ 0 = 0 := by simp [ψ, fderiv_fun_neg, hDΦ]
  have h1 : fderiv ℝ ψ = fun x => -fderiv ℝ Φ x := by
    funext x
    exact fderiv_fun_neg
  have h2 : fderiv ℝ (fderiv ℝ ψ) = fun x => -fderiv ℝ (fderiv ℝ Φ) x := by
    rw [h1]
    funext x
    exact fderiv_fun_neg
  have h3 : fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) 0 := by
    rw [h2]
    exact fderiv_fun_neg (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ Φ)) (x := 0)
  have h := normalAligned_implicitGraph_thirdFDeriv hF hψ hψ0 hq hDF hψD he u v w
  change fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) 0 u v w = _ at h
  rw [h3] at h
  change -(fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) 0 u v w) = _ at h
  rw [neg_div] at h
  linarith

end YAND
