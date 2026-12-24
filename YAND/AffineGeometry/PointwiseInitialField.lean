import YAND.AffineGeometry.PointwiseAmbient
import YAND.AffineGeometry.ParametricProjection

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem transversal_change_data
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t s : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (htθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (hsθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) s.vector).det) :
    0 < t.conormal s.vector ∧ IsUnit (parametricFundamentalMatrix s).det := by
  let a := t.conormal s.vector
  let Z := t.tangentProjection s.vector
  have hv : s.vector = a • t.vector + fderiv ℝ X x Z :=
    (t.decomposition s.vector).symm.trans (add_comm _ _)
  have hf := transversalFrameMatrix_det_change (fderiv ℝ X x) t.vector a Z
  rw [← hv] at hf
  have ha : 0 < a := (mul_pos_iff_of_pos_right htθ).mp (hf ▸ hsθ)
  refine ⟨ha, ?_⟩
  have hh : parametricFundamentalMatrix s = a⁻¹ • parametricFundamentalMatrix t := by
    ext i j
    change fundamentalFormAt s (Pi.single i 1) (Pi.single j 1) =
      a⁻¹ * fundamentalFormAt t (Pi.single i 1) (Pi.single j 1)
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      fundamentalFormAt_change t s ha.ne' Z hv (Pi.single i 1) (Pi.single j 1)
  rw [hh, Matrix.det_smul]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha.ne')) hH.ne_zero)

theorem parametricScaleField_initial_change
    {X ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t s : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x) (hs : s.vector = ζ x)
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (htθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (hsθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) s.vector).det) :
    parametricScaleField X ζ x * parametricConormal X ξ x (ζ x) = parametricScaleField X ξ x := by
  have hsH := (transversal_change_data t s hH htθ hsθ).2
  obtain ⟨hp, hv⟩ := parametricNormalTransversal_volume s ζ hsH hsθ
  have hh := normalizedTransversal_conormal_eq t (parametricNormalTransversal s ζ hsH hsθ)
    hH htθ hp hv
  rw [parametricNormalTransversal_vector s hs hsH hsθ] at hh
  change t.conormal (parametricScaleField X ζ x • ζ x +
    fderiv ℝ X x (parametricCorrectionField X ζ x)) = _ at hh
  rw [map_add, map_smul, t.conormal_tangent, add_zero] at hh
  rw [parametricConormal_eq t ht]
  unfold parametricScaleField
  rw [parametricFundamentalField_eq t ht, ← ht]
  exact hh

theorem eventually_positive_nondegenerate_frame
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hξ : ContDiffAt ℝ 0 ξ x)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det) :
    ∀ᶠ y in 𝓝 x, 0 < (transversalFrameMatrix (fderiv ℝ X y) (ξ y)).det ∧
      IsUnit (parametricFundamentalField X ξ y).det := by
  have ht := isUnit_iff_ne_zero.mpr hθ.ne'
  have hL : ContDiffAt ℝ 0 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  have hf := (MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := 0)).contDiffAt.comp x
    (transversalFrameMatrix_contDiffAt 0 hL hξ)
  have hh := (MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := 0)).contDiffAt.comp x
    (parametricFundamentalField_contDiffAt 0 hX hξ ht)
  filter_upwards [hf.continuousAt.eventually (isOpen_Ioi.mem_nhds hθ),
    hh.continuousAt.eventually_ne hH.ne_zero] with y hy hz
  exact ⟨hy, isUnit_iff_ne_zero.mpr hz⟩

theorem parametricAffineNormal_initialField_independent_at
    {X ξ ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x) (hζ : ContDiffAt ℝ 1 ζ x)
    (t s : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x) (hs : s.vector = ζ x)
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (htθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (hsθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) s.vector).det) :
    parametricAffineNormal X ζ x = parametricAffineNormal X ξ x := by
  let a : (ι → ℝ) → ℝ := fun y => parametricConormal X ξ y (ζ y)
  let Z : (ι → ℝ) → (ι → ℝ) := fun y => parametricTangentProjection X ξ y (ζ y)
  have hX2 : ContDiffAt ℝ 2 X x := hX.of_le (by norm_num)
  have hξd := hξ.differentiableAt (by norm_num)
  have hζd := hζ.differentiableAt (by norm_num)
  have htF : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det := by
    rw [← ht]; exact transversalFrameMatrix_det_isUnit _ t
  have hsF : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ζ x)).det := by
    rw [← hs]; exact transversalFrameMatrix_det_isUnit _ s
  obtain ⟨hapos, hsH⟩ := transversal_change_data t s hH htθ hsθ
  have ha0 : 0 < a x := by
    change 0 < parametricConormal X ξ x (ζ x)
    rw [parametricConormal_eq t ht, ← hs]; exact hapos
  have htH : IsUnit (parametricFundamentalField X ξ x).det := by
    rw [parametricFundamentalField_eq t ht]; exact hH
  have hsH' : IsUnit (parametricFundamentalField X ζ x).det := by
    rw [parametricFundamentalField_eq s hs]; exact hsH
  have hn := eventually_positive_nondegenerate_frame hX2 (hξ.of_le (by norm_num))
    (ht ▸ htθ) htH
  have hnζ := eventually_positive_nondegenerate_frame hX2 (hζ.of_le (by norm_num))
    (hs ▸ hsθ) hsH'
  have hscale : (fun y => parametricScaleField X ζ y * a y) =ᶠ[𝓝 x] parametricScaleField X ξ := by
    filter_upwards [hn, hnζ] with y hy hz
    let ty := AffineTransversal.ofFrameDet _ _ (isUnit_iff_ne_zero.mpr hy.1.ne')
    let sy := AffineTransversal.ofFrameDet _ _ (isUnit_iff_ne_zero.mpr hz.1.ne')
    have hHy : IsUnit (parametricFundamentalMatrix ty).det := by
      rw [← parametricFundamentalField_eq ty rfl]; exact hy.2
    exact parametricScaleField_initial_change ty sy rfl rfl hHy hy.1 hz.1
  have hdecomp : ζ =ᶠ[𝓝 x] fun y => a y • ξ y + fderiv ℝ X y (Z y) := by
    filter_upwards [hn] with y hy
    let ty := AffineTransversal.ofFrameDet _ _ (isUnit_iff_ne_zero.mpr hy.1.ne')
    change ζ y = parametricConormal X ξ y (ζ y) • ξ y +
      fderiv ℝ X y (parametricTangentProjection X ξ y (ζ y))
    rw [parametricConormal_eq ty rfl, parametricTangentProjection_eq ty rfl]
    exact (ty.decomposition (ζ y)).symm.trans (add_comm _ _)
  have hcoeff := parametricCoefficientField_differentiableAt hX2 hξd hζd htF
  have ha : DifferentiableAt ℝ a x := differentiableAt_pi.1 hcoeff (Sum.inr ())
  have hZ : DifferentiableAt ℝ Z x := differentiableAt_pi.2 fun i =>
    differentiableAt_pi.1 hcoeff (Sum.inl i)
  have hsa := (parametricScaleField_contDiffAt 1 hX hζ hsF hsH').differentiableAt (by norm_num)
  have hDscale := hscale.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul hsa ha] at hDscale
  have hDdecomp := hdecomp.fderiv_eq (𝕜 := ℝ)
  have hscale0 := hscale.eq_of_nhds
  have hdecomp0 := hdecomp.eq_of_nhds
  have hZeq : parametricScaleField X ζ x • Z x + parametricCorrectionField X ζ x =
      parametricCorrectionField X ξ x := by
    rw [parametricCorrectionField_eq t ht]
    apply fundamentalCorrection_unique t hH
    intro u
    have hτ := transversalConnectionAt_change t s hX2 ha hξd hZ ha0.ne'
      ht (hs.trans hdecomp0) u
    change s.conormal (fderiv ℝ (fun y => a y • ξ y + fderiv ℝ X y (Z y)) x u) = _ at hτ
    rw [← hDdecomp] at hτ
    change transversalConnectionAt s ζ u = _ at hτ
    have hcor := parametricCorrectionField_equation s hs hsH u
    rw [hτ, fundamentalFormAt_change t s ha0.ne' (Z x) (by rw [ht]; exact hs.trans hdecomp0)] at hcor
    have hder := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L u) hDscale
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hder
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, map_add, map_smul]
    field_simp [ha0.ne'] at hcor
    rw [← hder, ← hscale0]
    linear_combination hcor
  unfold parametricAffineNormal
  rw [hdecomp0, smul_add, smul_smul, ← map_smul, add_assoc, ← map_add, hZeq, hscale0]

end YAND
