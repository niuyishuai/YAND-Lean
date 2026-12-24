import YAND.AffineGeometry.ParametricCoordinates
import YAND.AffineGeometry.ParametricCorrection
import YAND.AffineGeometry.ParametricVolume
import YAND.AffineGeometry.MatrixRegularity

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem affineTransversalScale_comp_contDiffAt (n : ℕ)
    {A : (ι → ℝ) → Matrix ι ι ℝ} {θ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hA : ContDiffAt ℝ n A x) (hθ : ContDiffAt ℝ n θ x)
    (hd : IsUnit (A x).det) (ht : θ x ≠ 0) :
    ContDiffAt ℝ n (fun y => affineTransversalScale (A y) (θ y)) x := by
  have hh := (MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := n)).contDiffAt.comp x hA
  exact ((hh.abs hd.ne_zero).div (hθ.pow 2) (pow_ne_zero 2 ht)).rpow_const_of_ne
    (div_ne_zero (abs_ne_zero.mpr hd.ne_zero) (pow_ne_zero 2 ht))

/-- Positive-volume scale computed from the actual field and its first two derivatives. -/
noncomputable def parametricScaleField
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) : ℝ :=
  affineTransversalScale (parametricFundamentalField X ξ x)
    (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det

noncomputable def parametricScaleDifferential
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  fun i => fderiv ℝ (parametricScaleField X ξ) x (Pi.single i 1)

/-- Tangential solution of `h(·,Z) = -da-aτ` for the actual initial field. -/
noncomputable def parametricCorrectionField
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  -((parametricFundamentalField X ξ x)⁻¹ *ᵥ
    (parametricScaleDifferential X ξ x + parametricScaleField X ξ x • parametricConnectionField X ξ x))

/-- Candidate Blaschke field; its geometric conditions are proved separately. -/
noncomputable def parametricAffineNormal
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) : (ι ⊕ Unit) → ℝ :=
  parametricScaleField X ξ x • ξ x + fderiv ℝ X x (parametricCorrectionField X ξ x)

theorem parametricScaleField_contDiffAt (n : ℕ)
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 2) X x) (hξ : ContDiffAt ℝ n ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det) :
    ContDiffAt ℝ n (parametricScaleField X ξ) x := by
  have hL : ContDiffAt ℝ n (fderiv ℝ X) x := hX.fderiv_right (by gcongr; norm_num)
  exact affineTransversalScale_comp_contDiffAt n
    (parametricFundamentalField_contDiffAt n hX hξ ht)
    ((MatrixCalculus.contDiff_det (𝕜 := ℝ) (n := n)).contDiffAt.comp x
      (transversalFrameMatrix_contDiffAt n hL hξ)) hH ht.ne_zero

theorem parametricScaleDifferential_contDiffAt (n : ℕ)
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 3) X x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det) :
    ContDiffAt ℝ n (parametricScaleDifferential X ξ) x := by
  have ha : ContDiffAt ℝ (n + 1) (parametricScaleField X ξ) x :=
    parametricScaleField_contDiffAt (n + 1)
      (by convert hX using 1; norm_num [Nat.cast_add, add_assoc]) hξ ht hH
  have hd : ContDiffAt ℝ n (fderiv ℝ (parametricScaleField X ξ)) x := ha.fderiv_right (by simp)
  exact contDiffAt_pi.2 fun i => hd.clm_apply contDiffAt_const

theorem parametricCorrectionField_contDiffAt (n : ℕ)
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 3) X x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det) :
    ContDiffAt ℝ n (parametricCorrectionField X ξ) x := by
  have hX2 : ContDiffAt ℝ (n + 2) X x := hX.of_le (by gcongr; norm_num)
  have hX1 : ContDiffAt ℝ (n + 1) X x := hX.of_le (by gcongr; norm_num)
  have hξ0 : ContDiffAt ℝ n ξ x := hξ.of_le (by simp)
  have hi := (MatrixCalculus.contDiffAt_matrix_inv n _ hH).comp x
    (parametricFundamentalField_contDiffAt n hX2 hξ0 ht)
  have hb := (parametricScaleDifferential_contDiffAt n hX hξ ht hH).add
    ((parametricScaleField_contDiffAt n hX2 hξ0 ht hH).smul
      (parametricConnectionField_contDiffAt n hX1 hξ ht))
  apply ContDiffAt.neg
  apply contDiffAt_pi.2
  intro i
  change ContDiffAt ℝ n (fun y => ∑ j,
    (parametricFundamentalField X ξ y)⁻¹ i j *
      (parametricScaleDifferential X ξ y + parametricScaleField X ξ y • parametricConnectionField X ξ y) j) x
  exact ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.1 (contDiffAt_pi.1 hi i) j).mul (contDiffAt_pi.1 hb j))

theorem parametricAffineNormal_contDiffAt (n : ℕ)
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 3) X x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det) :
    ContDiffAt ℝ n (parametricAffineNormal X ξ) x := by
  have ha := parametricScaleField_contDiffAt n
    (hX.of_le (by gcongr; norm_num)) (hξ.of_le (by simp)) ht hH
  have hL : ContDiffAt ℝ n (fderiv ℝ X) x := hX.fderiv_right (by gcongr; norm_num)
  exact (ha.smul (hξ.of_le (by simp))).add
    (hL.clm_apply (parametricCorrectionField_contDiffAt n hX hξ ht hH))

theorem parametricCorrectionField_eq
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x) :
    parametricCorrectionField X ξ x = fundamentalCorrection t
      (fderiv ℝ (parametricScaleField X ξ) x + parametricScaleField X ξ x • transversalConnectionAt t ξ) := by
  unfold parametricCorrectionField fundamentalCorrection
  rw [parametricFundamentalField_eq t hξ]
  congr 1
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, parametricScaleDifferential,
    parametricConnectionField_eq t hξ, _root_.add_apply, _root_.smul_apply]

theorem parametricAffineNormal_smoothAt
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ ∞ X x) (hξ : ContDiffAt ℝ ∞ ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det)
    (hH : IsUnit (parametricFundamentalField X ξ x).det) :
    ContDiffAt ℝ ∞ (parametricAffineNormal X ξ) x := by
  apply contDiffAt_infty.2
  intro n
  apply parametricAffineNormal_contDiffAt n
  · convert contDiffAt_infty.1 hX (n + 3) using 1; norm_cast
  · convert contDiffAt_infty.1 hξ (n + 1) using 1; norm_cast
  · exact ht
  · exact hH

theorem parametricCorrectionField_equation
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x)
    (hH : IsUnit (parametricFundamentalMatrix t).det) (u : ι → ℝ) :
    parametricScaleField X ξ x * transversalConnectionAt t ξ u +
      fderiv ℝ (parametricScaleField X ξ) x u + fundamentalFormAt t u (parametricCorrectionField X ξ x) = 0 := by
  rw [parametricCorrectionField_eq t hξ]
  have h := fundamentalCorrection_equation t hH
    (fderiv ℝ (parametricScaleField X ξ) x + parametricScaleField X ξ x • transversalConnectionAt t ξ) u
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
  linarith

/-- The constructed normal value is a genuine transversal, not only an ambient vector. -/
noncomputable def parametricNormalTransversal
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det) :
    AffineTransversal (fderiv ℝ X x) :=
  volumeNormalizedTransversal t hH hθ (parametricCorrectionField X ξ x)

theorem parametricNormalTransversal_vector
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x)
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det) :
    (parametricNormalTransversal t ξ hH hθ).vector = parametricAffineNormal X ξ x := by
  have hs : parametricScaleField X ξ x = affineTransversalScale (parametricFundamentalMatrix t)
      (transversalFrameMatrix (fderiv ℝ X x) t.vector).det := by
    unfold parametricScaleField
    rw [parametricFundamentalField_eq t hξ, ← hξ]
  change affineTransversalScale (parametricFundamentalMatrix t)
    (transversalFrameMatrix (fderiv ℝ X x) t.vector).det • t.vector +
    fderiv ℝ X x (parametricCorrectionField X ξ x) =
    parametricScaleField X ξ x • ξ x + fderiv ℝ X x (parametricCorrectionField X ξ x)
  rw [hs, hξ]

theorem parametricNormalTransversal_volume
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det) :
    0 < (transversalFrameMatrix (fderiv ℝ X x) (parametricNormalTransversal t ξ hH hθ).vector).det ∧
    (transversalFrameMatrix (fderiv ℝ X x) (parametricNormalTransversal t ξ hH hθ).vector).det =
      Real.sqrt |(parametricFundamentalMatrix (parametricNormalTransversal t ξ hH hθ)).det| :=
  volumeNormalizedTransversal_volume t hH hθ _

theorem parametricAffineNormal_transversalConnection_zero
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x)
    (hX : ContDiffAt ℝ 4 X x) (hξsmooth : ContDiffAt ℝ 2 ξ x)
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det) (u : ι → ℝ) :
    transversalConnectionAt (parametricNormalTransversal t ξ hH hθ) (parametricAffineNormal X ξ) u = 0 := by
  have ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det := by
    rw [← hξ]
    exact transversalFrameMatrix_det_isUnit _ t
  have hh : IsUnit (parametricFundamentalField X ξ x).det := by
    rw [parametricFundamentalField_eq t hξ]
    exact hH
  have ha := (parametricScaleField_contDiffAt 2 hX hξsmooth ht hh).differentiableAt (by norm_num)
  have hz := (parametricCorrectionField_contDiffAt 1 hX hξsmooth ht hh).differentiableAt (by norm_num)
  have hap : 0 < parametricScaleField X ξ x := by
    apply affineTransversalScale_pos hh
    rw [← hξ]
    exact hθ
  have hc := transversalConnectionAt_change t (parametricNormalTransversal t ξ hH hθ)
    (hX.of_le (by norm_num)) ha (hξsmooth.differentiableAt (by norm_num)) hz hap.ne'
    hξ (parametricNormalTransversal_vector t hξ hH hθ) u
  change transversalConnectionAt (parametricNormalTransversal t ξ hH hθ)
    (parametricAffineNormal X ξ) u = _ at hc
  rw [parametricCorrectionField_equation t hξ hH u, zero_div] at hc
  exact hc

end YAND
