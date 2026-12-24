import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open Bundle
open scoped Manifold ContDiff
namespace YAND.Paper

/-- Theorem A.5, including the actual smooth connection, symmetric smooth bilinear form,
standard torsion tensor, ambient derivative, and uniqueness of the direct-sum coefficients. -/
def GaussClaim (E F M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] : Prop :=
  ∀ X ξ : M → F,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ →
    (∀ p, Function.Injective (mvfderiv 𝓘(ℝ, E) X p)) →
    (∀ p, ξ p ∉ Set.range (mvfderiv 𝓘(ℝ, E) X p)) →
    Module.finrank ℝ F = Module.finrank ℝ E + 1 →
    ∃ cov : (∀ p : M, TangentSpace 𝓘(ℝ, E) p) →
      ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p,
    ∃ h : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ,
    ∃ hc : IsCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace 𝓘(ℝ, E)) E cov Set.univ,
      ContMDiffCovariantDerivativeOn (I := 𝓘(ℝ, E)) (V := TangentSpace 𝓘(ℝ, E)) E ∞ cov Set.univ ∧
      ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p => (⟨p, h p⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun p : M => TangentSpace 𝓘(ℝ, E) p →L[ℝ]
            TangentSpace 𝓘(ℝ, E) p →L[ℝ] Bundle.Trivial M ℝ p))) ∧
      (∀ p u v, h p u v = h p v u) ∧ (∀ p, hc.torsion p = 0) ∧
      ∀ (p : M) (V : ∀ q : M, TangentSpace 𝓘(ℝ, E) q),
        MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent
          (fun q => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, E) M)) p →
        ∀ u : TangentSpace 𝓘(ℝ, E) p,
          mvfderiv 𝓘(ℝ, E) (fun q => mvfderiv 𝓘(ℝ, E) X q (V q)) p u =
            mvfderiv 𝓘(ℝ, E) X p (cov V p u) + h p u (V p) • ξ p ∧
          ∀ a : TangentSpace 𝓘(ℝ, E) p × ℝ,
            mvfderiv 𝓘(ℝ, E) (fun q => mvfderiv 𝓘(ℝ, E) X q (V q)) p u =
              mvfderiv 𝓘(ℝ, E) X p a.1 + a.2 • ξ p → a = (cov V p u, h p u (V p))

end YAND.Paper
