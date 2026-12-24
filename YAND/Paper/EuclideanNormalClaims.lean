import YAND.AffineGeometry.EuclideanFundamental
import YAND.AffineGeometry.ManifoldBlaschke
import Mathlib.Analysis.Matrix.PosDef

open Module

open Bundle Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND.Paper

/-- A.12 for the actual manifold immersion and Blaschke field. The curvature is computed from
true first/second derivatives and is also the product of principal curvatures. -/
def EuclideanNormalClaim (ι M : Type*) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] : Prop :=
  ∀ X η : M → ((ι ⊕ Unit) → ℝ),
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ X → IsManifoldBlaschkeField X η →
    ∀ (p : M) (ν : (ι ⊕ Unit) → ℝ),
      ν ⬝ᵥ ν = 1 →
      (∀ u : TangentSpace 𝓘(ℝ, ι → ℝ) p, ν ⬝ᵥ mvfderiv 𝓘(ℝ, ι → ℝ) X p u = 0) →
      let Xc := X ∘ (chartAt (ι → ℝ) p).symm
      let y := chartAt (ι → ℝ) p p
      let G := euclideanTangentGram (fderiv ℝ Xc y)
      let II := euclideanSecondFundamentalMatrix Xc y ν
      0 < (transversalFrameMatrix (fderiv ℝ Xc y) ν).det → II.PosDef →
      let K := euclideanGaussKronecker Xc y ν
      0 < K ∧ ν ⬝ᵥ η p = K ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) ∧
      (∃ u : TangentSpace 𝓘(ℝ, ι → ℝ) p,
        η p = K ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) • ν + mvfderiv 𝓘(ℝ, ι → ℝ) X p u) ∧
      ∃ b : Basis (Fin (Fintype.card ι)) ℝ (ι → ℝ),
      ∃ k : Fin (Fintype.card ι) → ℝ,
        (∀ i, 0 < k i) ∧ (∀ i, (G⁻¹ * II) *ᵥ b i = k i • b i) ∧
        (∀ i j, fderiv ℝ Xc y (b i) ⬝ᵥ fderiv ℝ Xc y (b j) = if i = j then 1 else 0) ∧
        K = ∏ i, k i

end YAND.Paper
