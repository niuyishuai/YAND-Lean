import YAND.AffineGeometry.ParametricGerm

open Filter
open scoped Topology Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem parametricFundamentalField_congr_germ
    {X Y ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : X =ᶠ[𝓝 x] Y) (hξ : ξ =ᶠ[𝓝 x] ζ) :
    parametricFundamentalField X ξ =ᶠ[𝓝 x] parametricFundamentalField Y ζ := by
  filter_upwards [hX.fderiv (𝕜 := ℝ), (hX.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ), hξ] with y hD hDD hξy
  unfold parametricFundamentalField parametricConormal
  rw [hD, hDD, hξy]

theorem parametricScaleField_congr_germ
    {X Y ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : X =ᶠ[𝓝 x] Y) (hξ : ξ =ᶠ[𝓝 x] ζ) :
    parametricScaleField X ξ =ᶠ[𝓝 x] parametricScaleField Y ζ := by
  filter_upwards [parametricFundamentalField_congr_germ hX hξ, hX.fderiv (𝕜 := ℝ), hξ]
    with y hH hD hξy
  simp only [parametricScaleField, hH, hD, hξy]

theorem parametricAffineNormal_congr_germ
    {X Y ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : X =ᶠ[𝓝 x] Y) (hξ : ξ =ᶠ[𝓝 x] ζ) :
    parametricAffineNormal X ξ x = parametricAffineNormal Y ζ x := by
  have hH := (parametricFundamentalField_congr_germ hX hξ).eq_of_nhds
  have ha := (parametricScaleField_congr_germ hX hξ).eq_of_nhds
  have hDa := (parametricScaleField_congr_germ hX hξ).fderiv_eq (𝕜 := ℝ)
  have hD := hX.fderiv_eq (𝕜 := ℝ)
  have hDξ := hξ.fderiv_eq (𝕜 := ℝ)
  have hξx := hξ.eq_of_nhds
  unfold parametricAffineNormal parametricCorrectionField parametricScaleDifferential
    parametricConnectionField parametricConormal
  rw [hH, ha, hDa, hD, hDξ, hξx]

end YAND
