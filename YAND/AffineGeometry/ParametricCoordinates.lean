import YAND.AffineGeometry.ParametricVolume
import YAND.AffineGeometry.MatrixRegularity

open Matrix
open scoped Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem AffineTransversal.inverseFrame_coordinates
    {L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ)} (t : AffineTransversal L)
    (w : (ι ⊕ Unit) → ℝ) :
    (transversalFrameMatrix L t.vector)⁻¹ *ᵥ w =
      Sum.elim (t.tangentProjection w) (fun _ => t.conormal w) := by
  apply (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (transversalFrameMatrix_det_isUnit L t)))
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (transversalFrameMatrix_det_isUnit L t),
    Matrix.one_mulVec, transversalFrameMatrix_mulVec]
  exact (t.decomposition w).symm

/-- The normal coefficient computed from the inverse of the actual coordinate frame. -/
noncomputable def parametricConormal
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) (w : (ι ⊕ Unit) → ℝ) : ℝ :=
  ((transversalFrameMatrix (fderiv ℝ X x) (ξ x))⁻¹ *ᵥ w) (Sum.inr ())

theorem parametricConormal_eq
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x) (w : (ι ⊕ Unit) → ℝ) :
    parametricConormal X ξ x w = t.conormal w := by
  unfold parametricConormal
  rw [← hξ, t.inverseFrame_coordinates]
  rfl

/-- Entries of the fundamental form, without a proof-valued choice of frames. -/
noncomputable def parametricFundamentalField
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => parametricConormal X ξ x
    (fderiv ℝ (fderiv ℝ X) x (Pi.single i 1) (Pi.single j 1))

theorem parametricFundamentalField_eq
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x) :
    parametricFundamentalField X ξ x = parametricFundamentalMatrix t := by
  ext i j
  exact parametricConormal_eq t hξ _

/-- Coordinate entries of the actual transversal connection form. -/
noncomputable def parametricConnectionField
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  fun i => parametricConormal X ξ x (fderiv ℝ ξ x (Pi.single i 1))

theorem parametricConnectionField_eq
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x) (i : ι) :
    parametricConnectionField X ξ x i = transversalConnectionAt t ξ (Pi.single i 1) :=
  parametricConormal_eq t hξ _

theorem transversalFrameMatrix_contDiffAt (n : ℕ)
    {L : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ))}
    {ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hL : ContDiffAt ℝ n L x) (hξ : ContDiffAt ℝ n ξ x) :
    ContDiffAt ℝ n (fun y => transversalFrameMatrix (L y) (ξ y)) x := by
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  cases j with
  | inl j => exact contDiffAt_pi.1 (hL.clm_apply contDiffAt_const) i
  | inr j => exact contDiffAt_pi.1 hξ i

theorem parametricConormal_contDiffAt (n : ℕ)
    {X ξ w : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 1) X x) (hξ : ContDiffAt ℝ n ξ x)
    (hw : ContDiffAt ℝ n w x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) :
    ContDiffAt ℝ n (fun y => parametricConormal X ξ y (w y)) x := by
  have hL : ContDiffAt ℝ n (fderiv ℝ X) x := hX.fderiv_right (by simp)
  have hi := (MatrixCalculus.contDiffAt_matrix_inv n _ ht).comp x
    (transversalFrameMatrix_contDiffAt n hL hξ)
  change ContDiffAt ℝ n (fun y => ∑ j,
    (transversalFrameMatrix (fderiv ℝ X y) (ξ y))⁻¹ (Sum.inr ()) j * w y j) x
  exact ContDiffAt.sum fun j _ =>
    ((contDiffAt_pi.1 (contDiffAt_pi.1 hi (Sum.inr ())) j).mul (contDiffAt_pi.1 hw j))

theorem parametricFundamentalField_contDiffAt (n : ℕ)
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 2) X x) (hξ : ContDiffAt ℝ n ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) :
    ContDiffAt ℝ n (parametricFundamentalField X ξ) x := by
  have h1 : ContDiffAt ℝ (n + 1) (fderiv ℝ X) x :=
    hX.fderiv_right (by norm_num [add_assoc])
  have h2 : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ X)) x := h1.fderiv_right (by simp)
  exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j =>
    parametricConormal_contDiffAt n (hX.of_le (by gcongr; norm_num)) hξ
      ((h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const) ht

theorem parametricConnectionField_contDiffAt (n : ℕ)
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ (n + 1) X x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) :
    ContDiffAt ℝ n (parametricConnectionField X ξ) x := by
  have hd : ContDiffAt ℝ n (fderiv ℝ ξ) x := hξ.fderiv_right (by simp)
  exact contDiffAt_pi.2 fun i =>
    parametricConormal_contDiffAt n hX (hξ.of_le (by simp))
      (hd.clm_apply contDiffAt_const) ht

end YAND
