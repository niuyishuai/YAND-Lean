import YAND
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace ManifoldGeometryValidation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
  [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

theorem uniqueSmoothNormalOnActualManifold
    {X : M → ((ι ⊕ Unit) → ℝ)}
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ X)
    (hor : YAND.HasPositiveChartTransitions (ι := ι) (M := M))
    (hnd : YAND.IsChartNondegenerateImmersion X) :
    ∃! ξ : M → ((ι ⊕ Unit) → ℝ),
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ ξ ∧ YAND.IsManifoldBlaschkeField X ξ := by
  obtain ⟨ξ, hs, hg, hu⟩ := YAND.manifoldBlaschke_existsUnique hX hor hnd
  exact ⟨ξ, ⟨hs, hg⟩, fun ζ hζ => hu ζ hζ.2⟩

theorem arbitraryCandidatesIdentified
    {X ξ ζ : M → ((ι ⊕ Unit) → ℝ)}
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) 2 X)
    (hξ : YAND.IsManifoldBlaschkeField X ξ) (hζ : YAND.IsManifoldBlaschkeField X ζ) :
    ξ = ζ ∧ YAND.IsChartNondegenerateImmersion X :=
  ⟨hξ.unique hζ hX, hξ.isChartNondegenerateImmersion⟩

theorem actualManifoldImmersion
    {X : M → ((ι ⊕ Unit) → ℝ)} (hnd : YAND.IsChartNondegenerateImmersion X)
    (hX : MDifferentiable 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X) :
    ∀ m, Function.Injective (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) X m) :=
  hnd.injective_mfderiv hX

theorem manifoldAmbientCovariance
    {X ξ ζ : M → ((ι ⊕ Unit) → ℝ)}
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) 2 X)
    (hξ : YAND.IsManifoldBlaschkeField X ξ)
    (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ)
    (hA : (LinearMap.toMatrix' A.toLinearMap).det = 1)
    (hζ : YAND.IsManifoldBlaschkeField (fun m => A (X m) + b) ζ) :
    ζ = fun m => A (ξ m) :=
  YAND.manifoldBlaschke_ambientAffine_unique hX hξ A b hA hζ

theorem standardModelChartsAreOriented :
    YAND.HasPositiveChartTransitions (ι := ι) (M := ι → ℝ) := by
  intro p q x hx
  change 0 < (LinearMap.toMatrix' (fderiv ℝ (id : (ι → ℝ) → (ι → ℝ)) x).toLinearMap).det
  simp

theorem parameterSpaceHasGenuineManifoldNormal
    {X : (ι → ℝ) → ((ι ⊕ Unit) → ℝ)} (hX : ContDiff ℝ ∞ X)
    (hnd : ∀ x, ∃ t : YAND.AffineTransversal (fderiv ℝ X x),
      IsUnit (YAND.parametricFundamentalMatrix t).det) :
    ∃ ξ : (ι → ℝ) → ((ι ⊕ Unit) → ℝ),
      ContDiff ℝ ∞ ξ ∧ YAND.IsManifoldBlaschkeField X ξ ∧
      YAND.IsParametricBlaschkeFieldOn X Set.univ ξ := by
  have hcnd : YAND.IsChartNondegenerateImmersion X := by
    intro p x hx
    change ∃ t : YAND.AffineTransversal (fderiv ℝ X x),
      IsUnit (YAND.parametricFundamentalMatrix t).det
    exact hnd x
  obtain ⟨ξ, hs, hg, _⟩ := YAND.manifoldBlaschke_existsUnique hX.contMDiff
    standardModelChartsAreOriented hcnd
  refine ⟨ξ, hs.contDiff, hg, ?_⟩
  exact hg (0 : ι → ℝ)

end ManifoldGeometryValidation

#print axioms ManifoldGeometryValidation.uniqueSmoothNormalOnActualManifold
#print axioms ManifoldGeometryValidation.arbitraryCandidatesIdentified
#print axioms ManifoldGeometryValidation.actualManifoldImmersion
#print axioms ManifoldGeometryValidation.manifoldAmbientCovariance
#print axioms ManifoldGeometryValidation.standardModelChartsAreOriented
#print axioms ManifoldGeometryValidation.parameterSpaceHasGenuineManifoldNormal
