import YAND.AffineGeometry.ParametricNormal

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tangential coefficients relative to the actual initial coordinate frame. -/
noncomputable def parametricTangentProjection
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (x : ι → ℝ)
    (w : (ι ⊕ Unit) → ℝ) : ι → ℝ :=
  fun i => ((transversalFrameMatrix (fderiv ℝ X x) (ξ x))⁻¹ *ᵥ w) (Sum.inl i)

theorem parametricTangentProjection_eq
    {X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x)) (hξ : t.vector = ξ x) (w : (ι ⊕ Unit) → ℝ) :
    parametricTangentProjection X ξ x w = t.tangentProjection w := by
  ext i
  unfold parametricTangentProjection
  rw [← hξ, t.inverseFrame_coordinates]
  rfl

theorem parametricCoefficientField_differentiableAt
    {X ξ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η x)
    (ht : IsUnit (transversalFrameMatrix (fderiv ℝ X x) (ξ x)).det) :
    DifferentiableAt ℝ (fun y => (transversalFrameMatrix (fderiv ℝ X y) (ξ y))⁻¹ *ᵥ η y) x := by
  have hL : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hm : DifferentiableAt ℝ (fun y => transversalFrameMatrix (fderiv ℝ X y) (ξ y)) x := by
    apply differentiableAt_pi.2
    intro i
    apply differentiableAt_pi.2
    intro j
    cases j with
    | inl j => exact differentiableAt_pi.1 (hL.clm_apply (differentiableAt_const _)) i
    | inr j => exact differentiableAt_pi.1 hξ i
  have hi := ((MatrixCalculus.contDiffAt_matrix_inv 1 _ ht).differentiableAt (by norm_num)).comp x hm
  apply differentiableAt_pi.2
  intro i
  change DifferentiableAt ℝ (fun y => ∑ j,
    (transversalFrameMatrix (fderiv ℝ X y) (ξ y))⁻¹ i j * η y j) x
  exact DifferentiableAt.fun_sum fun j _ =>
    ((differentiableAt_pi.1 (differentiableAt_pi.1 hi i) j).mul (differentiableAt_pi.1 hη j))

theorem normalizedTransversal_conormal_eq
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t s : AffineTransversal (fderiv ℝ X x))
    (hH : IsUnit (parametricFundamentalMatrix t).det)
    (hθ : 0 < (transversalFrameMatrix (fderiv ℝ X x) t.vector).det)
    (hspos : 0 < (transversalFrameMatrix (fderiv ℝ X x) s.vector).det)
    (hsvol : (transversalFrameMatrix (fderiv ℝ X x) s.vector).det =
      Real.sqrt |(parametricFundamentalMatrix s).det|) :
    t.conormal s.vector = affineTransversalScale (parametricFundamentalMatrix t)
      (transversalFrameMatrix (fderiv ℝ X x) t.vector).det := by
  let a := t.conormal s.vector
  let Z := t.tangentProjection s.vector
  have hv : s.vector = a • t.vector + fderiv ℝ X x Z :=
    (t.decomposition s.vector).symm.trans (add_comm _ _)
  have hf := transversalFrameMatrix_det_change (fderiv ℝ X x) t.vector a Z
  rw [← hv] at hf
  have ha : 0 < a := by
    rw [hf] at hspos
    exact (mul_pos_iff_of_pos_right hθ).mp hspos
  have hh : parametricFundamentalMatrix s = a⁻¹ • parametricFundamentalMatrix t := by
    ext i j
    change fundamentalFormAt s (Pi.single i 1) (Pi.single j 1) =
      a⁻¹ * fundamentalFormAt t (Pi.single i 1) (Pi.single j 1)
    simpa only [div_eq_mul_inv, mul_comm] using
      fundamentalFormAt_change t s ha.ne' Z hv (Pi.single i 1) (Pi.single j 1)
  exact affineTransversalScale_unique_of_volume hH ha hθ (by rw [← hf, ← hh]; exact hsvol)

end YAND
