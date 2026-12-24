import YAND.AffineGeometry.AmbientDifferential
import YAND.AffineGeometry.ParametricPatch

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem parametricFundamentalMatrix_ambientAffine
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x))
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (s : AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x)) (hs : s.vector = A t.vector) :
    parametricFundamentalMatrix s = parametricFundamentalMatrix t := by
  ext i j
  exact fundamentalFormAt_ambientAffine t A b s hs _ _

theorem transversalFrameMatrix_det_ambientAffine
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {x : ι → ℝ}
    (t : AffineTransversal (fderiv ℝ X x))
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (s : AffineTransversal (fderiv ℝ (fun y => A (X y) + b) x)) (hs : s.vector = A t.vector) :
    (transversalFrameMatrix (fderiv ℝ (fun y => A (X y) + b) x) s.vector).det =
      (LinearMap.toMatrix' A.toLinearMap).det * (transversalFrameMatrix (fderiv ℝ X x) t.vector).det := by
  rw [hs, fderiv_ambientAffine, transversalFrameMatrix_det_linearImage]

theorem IsParametricBlaschkeFieldOn.ambientAffine
    {X η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1) :
    IsParametricBlaschkeFieldOn (fun y => A (X y) + b) U (A ∘ η) := by
  intro x hx
  obtain ⟨hd, t, ht, hp, hv, hτ⟩ := hη x hx
  let s := t.ambientAffine A b
  have hs : s.vector = A t.vector := rfl
  have hf := transversalFrameMatrix_det_ambientAffine t A b s hs
  rw [hA, one_mul] at hf
  refine ⟨A.differentiableAt.comp x hd, s, ?_, ?_, ?_, ?_⟩
  · rw [hs, ht]; rfl
  · rw [hf]; exact hp
  · rw [hf, parametricFundamentalMatrix_ambientAffine t A b s hs]; exact hv
  · intro u
    rw [transversalConnectionAt_ambientAffine t A b s hs]
    exact hτ u

/-- Geometric uniqueness needs no separately supplied reference field. -/
theorem IsParametricBlaschkeFieldOn.unique
    {X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hη : IsParametricBlaschkeFieldOn X U η) (hζ : IsParametricBlaschkeFieldOn X U ζ)
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) : Set.EqOn η ζ U := by
  classical
  choose t ht hp hv hτ using fun x hx => (hη x hx).2
  have hh : ∀ x hx, IsUnit (parametricFundamentalMatrix (t x hx)).det := by
    intro x hx
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hvx := hv x hx
    rw [hz, abs_zero, Real.sqrt_zero] at hvx
    exact (hp x hx).ne' hvx
  have hd : DifferentiableOn ℝ η U := fun x hx => (hη x hx).1.differentiableWithinAt
  intro x hx
  exact (hη.eqOn_parametricAffineNormal hU hX hd t ht hh hp hx).trans
    (hζ.eqOn_parametricAffineNormal hU hX hd t ht hh hp hx).symm

theorem blaschkeField_ambientAffine_unique
    {X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hη : IsParametricBlaschkeFieldOn X U η)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1)
    (hζ : IsParametricBlaschkeFieldOn (fun y => A (X y) + b) U ζ) :
    Set.EqOn ζ (A ∘ η) U := by
  exact hζ.unique (hη.ambientAffine A b hA) hU
    ((A.contDiff.comp_contDiffOn hX).add contDiffOn_const)

end YAND
