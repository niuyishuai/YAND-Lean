import YAND

open scoped ContDiff Matrix.Norms.Elementwise
namespace ParametricPatchValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
  (hU : IsOpen U) (t : ∀ x ∈ U, YAND.AffineTransversal (fderiv ℝ X x))
  (hξ : ∀ x hx, (t x hx).vector = ξ x)
  (hH : ∀ x hx, IsUnit (YAND.parametricFundamentalMatrix (t x hx)).det)
  (hθ : ∀ x hx, 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) (t x hx).vector).det)

include hU t hξ hH hθ in
theorem genuineCandidatesUnique
    (hX : ContDiffOn ℝ 2 X U) (hξdiff : DifferentiableOn ℝ ξ U)
    (η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (hη : YAND.IsParametricBlaschkeFieldOn X U η) (hζ : YAND.IsParametricBlaschkeFieldOn X U ζ) :
    Set.EqOn η ζ U := by
  intro x hx
  exact (hη.eqOn_parametricAffineNormal hU hX hξdiff t hξ hH hθ hx).trans
    (hζ.eqOn_parametricAffineNormal hU hX hξdiff t hξ hH hθ hx).symm

include hU t hξ hH hθ in
theorem genuineFieldExistsOnPatch
    (hX : ContDiffOn ℝ 4 X U) (hξsmooth : ContDiffOn ℝ 2 ξ U) :
    ∃ η, YAND.IsParametricBlaschkeFieldOn X U η ∧
      ∀ ζ, YAND.IsParametricBlaschkeFieldOn X U ζ → Set.EqOn ζ η U :=
  YAND.parametricBlaschkeField_existsUniqueOn hU hX hξsmooth t hξ hH hθ

include hU t hξ hθ in
theorem indefiniteFieldExists
    (hX : ContDiffOn ℝ 4 X U) (hξsmooth : ContDiffOn ℝ 2 ξ U)
    (hnegative : ∀ x hx, (YAND.parametricFundamentalMatrix (t x hx)).det < 0) :
    ∃ η, YAND.IsParametricBlaschkeFieldOn X U η := by
  obtain ⟨η, hη, _⟩ := YAND.parametricBlaschkeField_existsUniqueOn hU hX hξsmooth t hξ
    (fun x hx => isUnit_iff_ne_zero.mpr (ne_of_lt (hnegative x hx))) hθ
  exact ⟨η, hη⟩

include hU t hξ hH hθ in
theorem initialFieldIndependence
    (ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (hX : ContDiffOn ℝ 4 X U) (hξsmooth : ContDiffOn ℝ 2 ξ U) (hζsmooth : ContDiffOn ℝ 2 ζ U)
    (s : ∀ x ∈ U, YAND.AffineTransversal (fderiv ℝ X x))
    (hζ : ∀ x hx, (s x hx).vector = ζ x)
    (hsH : ∀ x hx, IsUnit (YAND.parametricFundamentalMatrix (s x hx)).det)
    (hsθ : ∀ x hx, 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) (s x hx).vector).det) :
    Set.EqOn (YAND.parametricAffineNormal X ξ) (YAND.parametricAffineNormal X ζ) U :=
  YAND.parametricAffineNormal_initialField_independent hU hX hξsmooth hζsmooth t s hξ hζ hH hsH hθ hsθ

theorem emptyPatchNotGlobalUnique :
    ∃ η ζ : (Fin 0 → ℝ) → ((Fin 0 ⊕ Unit) → ℝ),
      YAND.IsParametricBlaschkeFieldOn (fun _ => 0) ∅ η ∧
      YAND.IsParametricBlaschkeFieldOn (fun _ => 0) ∅ ζ ∧ η ≠ ζ := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro x hx; exact False.elim hx
  · intro x hx; exact False.elim hx
  · intro he
    have h := congrFun (congrFun he 0) (Sum.inr ())
    norm_num at h

theorem univHasGenuineUniqueField
    (X ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ))
    (hX : ContDiff ℝ 4 X) (hξsmooth : ContDiff ℝ 2 ξ)
    (t : ∀ x, YAND.AffineTransversal (fderiv ℝ X x))
    (hξ : ∀ x, (t x).vector = ξ x)
    (hH : ∀ x, IsUnit (YAND.parametricFundamentalMatrix (t x)).det)
    (hθ : ∀ x, 0 < (YAND.transversalFrameMatrix (fderiv ℝ X x) (t x).vector).det) :
    ∃! η, YAND.IsParametricBlaschkeFieldOn X Set.univ η := by
  obtain ⟨η, hη, hu⟩ := YAND.parametricBlaschkeField_existsUniqueOn isOpen_univ
    hX.contDiffOn hξsmooth.contDiffOn (fun x _ => t x) (fun x _ => hξ x)
    (fun x _ => hH x) (fun x _ => hθ x)
  refine ⟨η, hη, fun ζ hζ => ?_⟩
  funext x
  exact hu ζ hζ (Set.mem_univ x)

end ParametricPatchValidation

#print axioms ParametricPatchValidation.genuineCandidatesUnique
#print axioms ParametricPatchValidation.genuineFieldExistsOnPatch
#print axioms ParametricPatchValidation.indefiniteFieldExists
#print axioms ParametricPatchValidation.initialFieldIndependence
#print axioms ParametricPatchValidation.emptyPatchNotGlobalUnique
#print axioms ParametricPatchValidation.univHasGenuineUniqueField
