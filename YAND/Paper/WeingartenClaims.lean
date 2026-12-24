import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

open Bundle
open scoped Manifold ContDiff
namespace YAND.Paper

/-- Theorem A.6: actual smooth tangent endomorphism and one-form, with the unique
Weingarten decomposition of the derivative of the prescribed transversal. -/
def WeingartenClaim (E F M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] : Prop :=
  ∀ X ξ : M → F,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ X → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ ξ →
    (∀ p, Function.Injective (mvfderiv 𝓘(ℝ, E) X p)) →
    (∀ p, ξ p ∉ Set.range (mvfderiv 𝓘(ℝ, E) X p)) →
    Module.finrank ℝ F = Module.finrank ℝ E + 1 →
    ∃ S : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p,
    ∃ tau : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ,
      ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun p => (⟨p, S p⟩ : TotalSpace (E →L[ℝ] E)
          (fun p : M => TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p))) ∧
      ContMDiff 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun p => (⟨p, tau p⟩ : TotalSpace (E →L[ℝ] ℝ)
          (fun p : M => TangentSpace 𝓘(ℝ, E) p →L[ℝ] Bundle.Trivial M ℝ p))) ∧
      (∀ p u, mvfderiv 𝓘(ℝ, E) ξ p u =
        -mvfderiv 𝓘(ℝ, E) X p (S p u) + tau p u • ξ p) ∧
      ∀ (S' : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p)
        (tau' : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ),
        (∀ p u, mvfderiv 𝓘(ℝ, E) ξ p u =
          -mvfderiv 𝓘(ℝ, E) X p (S' p u) + tau' p u • ξ p) → S' = S ∧ tau' = tau

end YAND.Paper
