import YAND.Paper.EuclideanNormalClaims
import YAND.AffineGeometry.ManifoldEuclideanNormal
import YAND.AffineGeometry.EuclideanCurvature
open Bundle Matrix
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace YAND.Paper
variable (ι M : Type*) [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]

theorem euclidean_normal : EuclideanNormalClaim ι M := by
  intro X η hX hη p ν hn ho
  dsimp only
  intro hθ hII
  obtain ⟨hK, hN, ht⟩ := hη.euclidean_normal_coefficient hX p ν hn ho hθ hII
  have hp := (chartAt (ι → ℝ) p).map_source (mem_chart_source (ι → ℝ) p)
  obtain ⟨_, t, _, _, _, _⟩ := hη p (chartAt (ι → ℝ) p p) hp
  exact ⟨hK, hN, ht, euclideanGaussKronecker_principal_curvatures _ _ t.tangent_injective ν hII⟩

end YAND.Paper
