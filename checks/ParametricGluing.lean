import YAND

open scoped ContDiff Matrix.Norms.Elementwise
namespace ParametricGluingValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem globalSmoothExistsUnique
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hnd : ∀ x ∈ U, ∃ t : YAND.AffineTransversal (fderiv ℝ X x),
      IsUnit (YAND.parametricFundamentalMatrix t).det) :
    ∃ η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ), ContDiffOn ℝ ∞ η U ∧
      YAND.IsParametricBlaschkeFieldOn X U η ∧
      ∀ ζ, YAND.IsParametricBlaschkeFieldOn X U ζ → Set.EqOn ζ η U :=
  YAND.parametricBlaschke_global_existsUniqueOn hU hX hnd

theorem overlappingDomainChoicesAgree
    (X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U V : Set (ι → ℝ))
    (hU : IsOpen U) (hV : IsOpen V) (hX : ContDiffOn ℝ 2 X (U ∩ V))
    (hη : YAND.IsParametricBlaschkeFieldOn X U η) (hζ : YAND.IsParametricBlaschkeFieldOn X V ζ) :
    Set.EqOn η ζ (U ∩ V) :=
  (hη.mono Set.inter_subset_left).unique (hζ.mono Set.inter_subset_right) (hU.inter hV) hX

theorem emptyDomainDoesNotForceEquality :
    ∃ η ζ : (Fin 0 → ℝ) → ((Fin 0 ⊕ Unit) → ℝ),
      ContDiffOn ℝ ∞ η ∅ ∧ ContDiffOn ℝ ∞ ζ ∅ ∧
      YAND.IsParametricBlaschkeFieldOn (fun _ => 0) ∅ η ∧
      YAND.IsParametricBlaschkeFieldOn (fun _ => 0) ∅ ζ ∧ η ≠ ζ := by
  refine ⟨fun _ => 0, fun _ => 1, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_⟩
  · intro x hx; exact False.elim hx
  · intro x hx; exact False.elim hx
  · intro he
    have h := congrFun (congrFun he 0) (Sum.inr ())
    norm_num at h

theorem univHasUniqueSmoothField
    (X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (hX : ContDiff ℝ ∞ X)
    (hnd : ∀ x, ∃ t : YAND.AffineTransversal (fderiv ℝ X x),
      IsUnit (YAND.parametricFundamentalMatrix t).det) :
    ∃! η : (ι → ℝ) → ((ι ⊕ Unit) → ℝ),
      ContDiff ℝ ∞ η ∧ YAND.IsParametricBlaschkeFieldOn X Set.univ η := by
  obtain ⟨η, hs, hg, hu⟩ := YAND.parametricBlaschke_global_existsUniqueOn isOpen_univ
    hX.contDiffOn (fun x _ => hnd x)
  refine ⟨η, ⟨contDiffOn_univ.mp hs, hg⟩, ?_⟩
  intro ζ hζ
  funext x
  exact hu ζ hζ.2 (Set.mem_univ x)

theorem arbitraryGluedAffineChoicesAgree
    (X η ζ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)) (U : Set (ι → ℝ))
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U)
    (hη : YAND.IsParametricBlaschkeFieldOn X U η)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1)
    (hζ : YAND.IsParametricBlaschkeFieldOn (fun y => A (X y) + b) U ζ) :
    Set.EqOn ζ (A ∘ η) U :=
  YAND.blaschkeField_ambientAffine_unique hU (hX.of_le (by simp)) hη A b hA hζ

end ParametricGluingValidation

#print axioms ParametricGluingValidation.globalSmoothExistsUnique
#print axioms ParametricGluingValidation.overlappingDomainChoicesAgree
#print axioms ParametricGluingValidation.emptyDomainDoesNotForceEquality
#print axioms ParametricGluingValidation.univHasUniqueSmoothField
#print axioms ParametricGluingValidation.arbitraryGluedAffineChoicesAgree
