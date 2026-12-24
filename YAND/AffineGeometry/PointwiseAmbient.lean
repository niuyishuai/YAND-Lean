import YAND.AffineGeometry.AmbientCovariance
import YAND.AffineGeometry.LocalTransversal

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant change in the magnitude of a volume-normalized affine normal. -/
noncomputable def affineAmbientFactor (ι : Type*) [Fintype ι] (d : ℝ) : ℝ :=
  ((d ^ 2) ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹))⁻¹

omit [DecidableEq ι] in
theorem affineAmbientFactor_pos {d : ℝ} (hd : d ≠ 0) : 0 < affineAmbientFactor ι d :=
  inv_pos.mpr (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hd) _)

omit [DecidableEq ι] in
@[simp] theorem affineAmbientFactor_one : affineAmbientFactor ι 1 = 1 := by
  simp [affineAmbientFactor]

theorem affineTransversalScale_ambient (H : Matrix ι ι ℝ) (d θ : ℝ) :
    affineTransversalScale H (d * θ) = affineAmbientFactor ι d * affineTransversalScale H θ := by
  have he : |H.det| / (d * θ) ^ 2 = (|H.det| / θ ^ 2) / d ^ 2 := by
    simp only [mul_pow, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  unfold affineTransversalScale affineAmbientFactor
  rw [he, Real.div_rpow (div_nonneg (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)]
  ring

theorem parametricFundamentalField_ambientAffine
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricFundamentalField (fun y => A (X y) + b) (A ∘ ξ) x =
      parametricFundamentalField X ξ x := by
  let s := t.ambientAffine A b
  have hs : s.vector = (A ∘ ξ) x := by change A t.vector = A (ξ x); rw [ht]
  rw [parametricFundamentalField_eq s hs, parametricFundamentalField_eq t ht]
  exact parametricFundamentalMatrix_ambientAffine t A b s rfl

theorem parametricConnectionField_ambientAffine
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricConnectionField (fun y => A (X y) + b) (A ∘ ξ) x =
      parametricConnectionField X ξ x := by
  let s := t.ambientAffine A b
  have hs : s.vector = (A ∘ ξ) x := by change A t.vector = A (ξ x); rw [ht]
  ext i
  rw [parametricConnectionField_eq s hs, parametricConnectionField_eq t ht]
  exact transversalConnectionAt_ambientAffine t A b s rfl ξ _

theorem parametricScaleField_ambientAffine
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricScaleField (fun y => A (X y) + b) (A ∘ ξ) x =
      affineAmbientFactor ι (LinearMap.toMatrix' A.toLinearMap).det * parametricScaleField X ξ x := by
  unfold parametricScaleField
  rw [parametricFundamentalField_ambientAffine t ht A b, fderiv_ambientAffine]
  change affineTransversalScale _ (transversalFrameMatrix
    (A.toContinuousLinearMap.comp (fderiv ℝ X x)) (A (ξ x))).det = _
  rw [transversalFrameMatrix_det_linearImage, affineTransversalScale_ambient]

theorem eventually_frameDet_isUnit
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hξ : ContDiffAt ℝ 0 ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) :
    ∀ᶠ y in 𝓝 x, IsUnit (transversalFrameMatrix (fderiv ℝ X y) (ξ y)).det := by
  have hL : ContDiffAt ℝ 0 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  have hf := (MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := 0)).contDiffAt.comp x
    (transversalFrameMatrix_contDiffAt 0 hL hξ)
  exact (hf.continuousAt.eventually_ne ht.ne_zero).mono fun y hy => isUnit_iff_ne_zero.mpr hy

theorem parametricScaleField_ambientAffine_germ
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hξ : ContDiffAt ℝ 0 ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricScaleField (fun y => A (X y) + b) (A ∘ ξ) =ᶠ[𝓝 x]
      fun y => affineAmbientFactor ι (LinearMap.toMatrix' A.toLinearMap).det * parametricScaleField X ξ y := by
  filter_upwards [eventually_frameDet_isUnit hX hξ ht] with y hy
  exact parametricScaleField_ambientAffine (AffineTransversal.ofFrameDet _ _ hy) rfl A b

theorem parametricScaleDifferential_ambientAffine
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricScaleDifferential (fun y => A (X y) + b) (A ∘ ξ) x =
      affineAmbientFactor ι (LinearMap.toMatrix' A.toLinearMap).det • parametricScaleDifferential X ξ x := by
  have he := (parametricScaleField_ambientAffine_germ (hX.of_le (by norm_num))
    (hξ.of_le (by norm_num)) ht A b).fderiv_eq (𝕜 := ℝ)
  have ha := (parametricScaleField_contDiffAt 1 hX hξ ht hH).differentiableAt (by norm_num)
  rw [fderiv_const_mul ha] at he
  ext i
  simp only [parametricScaleDifferential, he, _root_.smul_apply, Pi.smul_apply, smul_eq_mul]

theorem parametricCorrectionField_ambientAffine
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x)
    (t : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x)
    (hH : IsUnit (parametricFundamentalField X ξ x).det)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricCorrectionField (fun y => A (X y) + b) (A ∘ ξ) x =
      affineAmbientFactor ι (LinearMap.toMatrix' A.toLinearMap).det • parametricCorrectionField X ξ x := by
  have hframe : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det := by
    rw [← ht]; exact transversalFrameMatrix_det_isUnit _ t
  unfold parametricCorrectionField
  rw [parametricFundamentalField_ambientAffine t ht A b,
    parametricConnectionField_ambientAffine t ht A b,
    parametricScaleField_ambientAffine t ht A b,
    parametricScaleDifferential_ambientAffine hX hξ hframe hH A b,
    mul_smul, ← smul_add, Matrix.mulVec_smul, smul_neg]

/-- C³ pointwise covariance, derived without differentiating the affine-normal field. -/
theorem parametricAffineNormal_ambientAffine
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 3 X x) (hξ : ContDiffAt ℝ 1 ξ x)
    (t : AffineTransversal (fderiv ℝ X x)) (ht : t.vector = ξ x)
    (hH : IsUnit (parametricFundamentalField X ξ x).det)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ) :
    parametricAffineNormal (fun y => A (X y) + b) (A ∘ ξ) x =
      affineAmbientFactor ι (LinearMap.toMatrix' A.toLinearMap).det • A (parametricAffineNormal X ξ x) := by
  unfold parametricAffineNormal
  rw [parametricScaleField_ambientAffine t ht A b,
    parametricCorrectionField_ambientAffine hX hξ t ht hH A b, fderiv_ambientAffine]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul, map_add, smul_add, mul_smul]
  rfl

end YAND
