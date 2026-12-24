import YAND.AffineGeometry.EuclideanNormalCoefficient
import YAND.AffineGeometry.ManifoldBlaschke
import YAND.AffineGeometry.ManifoldChartStructures

open Bundle Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND
attribute [local instance] tangentFiberNormedAddCommGroup tangentFiberNormedSpace
variable {ι M : Type*} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem IsManifoldBlaschkeField.euclidean_normal_coefficient
    {X η : M → ((ι ⊕ Unit) → ℝ)} (hη : IsManifoldBlaschkeField X η)
    (hX : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, (ι ⊕ Unit) → ℝ) ∞ X)
    (p : M) (ν : (ι ⊕ Unit) → ℝ) (hn : ν ⬝ᵥ ν = 1)
    (ho : ∀ u : TangentSpace 𝓘(ℝ, ι → ℝ) p, ν ⬝ᵥ mvfderiv 𝓘(ℝ, ι → ℝ) X p u = 0)
    (hθ : 0 < (transversalFrameMatrix
      (fderiv ℝ (X ∘ (chartAt (ι → ℝ) p).symm) (chartAt (ι → ℝ) p p)) ν).det)
    (hII : (euclideanSecondFundamentalMatrix
      (X ∘ (chartAt (ι → ℝ) p).symm) (chartAt (ι → ℝ) p p) ν).PosDef) :
    let K := euclideanGaussKronecker (X ∘ (chartAt (ι → ℝ) p).symm) (chartAt (ι → ℝ) p p) ν
    0 < K ∧ ν ⬝ᵥ η p = K ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) ∧
    ∃ u : TangentSpace 𝓘(ℝ, ι → ℝ) p,
      η p = K ^ (((Fintype.card ι + 2 : ℕ) : ℝ)⁻¹) • ν + mvfderiv 𝓘(ℝ, ι → ℝ) X p u := by
  let c := chartAt (ι → ℝ) p
  have hp := c.map_source (mem_chart_source (ι → ℝ) p)
  have he : c.symm (c p) = p := c.left_inv (mem_chart_source (ι → ℝ) p)
  have hc (v : ι → ℝ) :
      fderiv ℝ (X ∘ c.symm) (c p) v =
        mvfderiv 𝓘(ℝ, ι → ℝ) X p
          (((mdifferentiable_chart (I := 𝓘(ℝ, ι → ℝ)) p).symm.mfderiv hp) v) := by
    rw [manifold_chart_derivative (hX.mdifferentiable (by simp)) p (c p) hp]
    change mvfderiv 𝓘(ℝ, ι → ℝ) X (c.symm (c p)) _ = _
    exact congrArg (fun q : M => mvfderiv 𝓘(ℝ, ι → ℝ) X q
      (show ι → ℝ from ((mdifferentiable_chart (I := 𝓘(ℝ, ι → ℝ)) p).symm.mfderiv hp) v)) he
  have ho' (v : ι → ℝ) : ν ⬝ᵥ fderiv ℝ (X ∘ c.symm) (c p) v = 0 := by
    rw [hc]
    exact ho _
  have hh := (hη p).euclidean_normal_coefficient hp ν hn ho' hθ hII
  obtain ⟨hK, hN, Z, hZ⟩ := hh
  have hv : (η ∘ c.symm) (c p) = η p := congrArg η he
  rw [hv] at hN hZ
  refine ⟨hK, hN, ((mdifferentiable_chart (I := 𝓘(ℝ, ι → ℝ)) p).symm.mfderiv hp) Z, ?_⟩
  rw [hc] at hZ
  exact hZ

end YAND
