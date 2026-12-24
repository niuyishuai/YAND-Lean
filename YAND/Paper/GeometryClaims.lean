import YAND.AffineGeometry.TransversalOrientation
import YAND.AffineGeometry.ManifoldBlaschke
import YAND.AffineGeometry.BlaschkeVolumeForms

open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND.Paper
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]

/-- The actual equiaffine and alternating-volume conditions in the chart cover. -/
def NormalizedFieldInCharts (X ξ : M → ((ι ⊕ Unit) → ℝ)) : Prop :=
  ∀ p : M, ∀ x ∈ (chartAt (ι → ℝ) p).target,
    DifferentiableAt ℝ (ξ ∘ (chartAt (ι → ℝ) p).symm) x ∧
    ∃ t : AffineTransversal (fderiv ℝ (X ∘ (chartAt (ι → ℝ) p).symm) x),
      t.vector = ξ ((chartAt (ι → ℝ) p).symm x) ∧
      0 < (transversalFrameMatrix
        (fderiv ℝ (X ∘ (chartAt (ι → ℝ) p).symm) x) t.vector).det ∧
      parametricInducedVolumeForm
        (fderiv ℝ (X ∘ (chartAt (ι → ℝ) p).symm) x) t.vector =
        parametricMetricVolumeForm (parametricFundamentalMatrix t) ∧
      ∀ u, transversalConnectionAt t (ξ ∘ (chartAt (ι → ℝ) p).symm) u = 0

/-- Theorem A.10: smooth existence, geometric uniqueness, and the two unoriented local choices. -/
def AffineNormalExistenceClaim (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Type*) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] : Prop :=
  ∀ X : M → ((ι ⊕ Unit) → ℝ),
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ X →
    HasPositiveChartTransitions (ι := ι) (M := M) → IsChartNondegenerateImmersion X →
    ∃ ξ : M → ((ι ⊕ Unit) → ℝ),
      ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ ξ ∧
      NormalizedFieldInCharts X ξ ∧
      (∀ ζ, NormalizedFieldInCharts X ζ → ζ = ξ) ∧
      ∀ (p : M) (V : Set (ι → ℝ)), IsOpen V → IsPreconnected V →
        V ⊆ (chartAt (ι → ℝ) p).target →
        let η := ξ ∘ (chartAt (ι → ℝ) p).symm
        IsUnorientedBlaschkeFieldOn (X ∘ (chartAt (ι → ℝ) p).symm) V η ∧
        IsUnorientedBlaschkeFieldOn (X ∘ (chartAt (ι → ℝ) p).symm) V (fun x => -η x) ∧
        (∀ ζ, IsUnorientedBlaschkeFieldOn (X ∘ (chartAt (ι → ℝ) p).symm) V ζ →
          Set.EqOn ζ η V ∨ Set.EqOn ζ (fun x => -η x) V) ∧
        (V.Nonempty → ¬Set.EqOn η (fun x => -η x) V)

/-- Theorem A.11, expressed by equality of actual data in every manifold chart. -/
def AffineDataCovarianceClaim (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Type*) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] : Prop :=
  ∀ X ξ : M → ((ι ⊕ Unit) → ℝ),
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ X →
    NormalizedFieldInCharts X ξ →
    ∀ (A : ((ι ⊕ Unit) → ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ)) (b : (ι ⊕ Unit) → ℝ),
      (LinearMap.toMatrix' A.toLinearMap).det = 1 →
      NormalizedFieldInCharts (fun m => A (X m) + b) (fun m => A (ξ m)) ∧
      ∀ ζ, NormalizedFieldInCharts (fun m => A (X m) + b) ζ →
        ζ = (fun m => A (ξ m)) ∧
        ∀ (p : M) (x : ι → ℝ), x ∈ (chartAt (ι → ℝ) p).target →
          ∀ (t : AffineTransversal (fderiv ℝ (X ∘ (chartAt (ι → ℝ) p).symm) x)),
            t.vector = ξ ((chartAt (ι → ℝ) p).symm x) →
          ∀ (s : AffineTransversal (fderiv ℝ
            (fun y => A (X ((chartAt (ι → ℝ) p).symm y)) + b) x)),
            s.vector = ζ ((chartAt (ι → ℝ) p).symm x) →
          (∀ u v, fundamentalFormAt s u v = fundamentalFormAt t u v) ∧
          (∀ V u, inducedConnectionAt s V u = inducedConnectionAt t V u)

end YAND.Paper
