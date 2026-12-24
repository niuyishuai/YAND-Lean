import YAND.Paper.GeometricCorrespondencesClaim
import YAND.Paper.AffineSearchClaims
import YAND.Paper.Claims
import YAND.Paper.CoordinateClaims
import YAND.Paper.DescentClaims
import YAND.Paper.DirectionCovarianceClaims
import YAND.Paper.EuclideanNormalClaims
import YAND.Paper.ExactClaims
import YAND.Paper.GaussClaims
import YAND.Paper.GeometryClaims
import YAND.Paper.GlobalClaims
import YAND.Paper.HybridClaims
import YAND.Paper.LocalIterationClaims
import YAND.Paper.LocalNewtonClaims
import YAND.Paper.LocalSearchClaims
import YAND.Paper.QuadraticClaims
import YAND.Paper.ScalarRunClaims
import YAND.Paper.SliceCentroidClaims
import YAND.Paper.SphereMomentClaims
import YAND.Paper.StrongClaims
import YAND.Paper.TangentBoundClaims
import YAND.Paper.TransferClaims
import YAND.Paper.WeingartenClaims
import YAND.Paper.WolfeClaims

/-!
# Complete theoretical target of the YAND paper

See docs/THEOREM_MAP.md for the result index and links to the formal statements.
The first 32 fields state the numbered theorems, lemmas and corollaries.
Six further fields give gradient and tangent bounds, existence of search
runs and local acceptance of full steps. The corresponding proofs are
assembled in YAND.Main. The target covers the mathematical results and
excludes the numerical experiments.
-/

open scoped Manifold ContDiff
section
universe uI uE uF uM uS
namespace YAND
open Paper

/-- All 32 numbered conclusions and six auxiliary obligations. -/
structure Target : Prop where
  /-- 2.2. -/
  theory_2_2 : SliceCentroidClaim
  /-- 2.3. -/
  theory_2_3 : SphereFourthMomentClaim
  /-- 3.1. -/
  theory_3_1 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    QuadraticAffineNormalClaim ι E
  /-- 3.2. -/
  theory_3_2 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    QuadraticExactStepClaim ι E
  /-- 4.1. -/
  theory_4_1 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineNormalDescentClaim ι E
  /-- 7.3. -/
  theory_7_3 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    AngleClaim E
  /-- 7.4. -/
  theory_7_4 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ArmijoLemmaClaim E
  /-- 7.5. -/
  theory_7_5 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ArmijoGlobalClaim E
  /-- 7.6. -/
  theory_7_6 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ArmijoStrongConvexClaim E
  /-- 7.8. -/
  theory_7_8 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ArmijoPLRateClaim E
  /-- 7.9. -/
  theory_7_9 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    StrongWolfeGlobalClaim E
  /-- 7.11. -/
  theory_7_11 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ExactDecreaseClaim E
  /-- 7.12. -/
  theory_7_12 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ExactPLRateClaim E
  /-- 7.13. -/
  theory_7_13 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ExactComparisonClaim E
  /-- 7.15. -/
  theory_7_15 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ScaledNewtonCoincidenceClaim ι E
  /-- 7.16. -/
  theory_7_16 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    LocalQuadraticIterationClaim ι E
  /-- 7.19. -/
  theory_7_19 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    HybridArmijoClaim ι E
  /-- 9.1. -/
  theory_9_1 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], GeometricCorrespondencesClaim E
  /-- 9.2. -/
  theory_9_2 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    DirectionCovarianceClaim ι E
  /-- 9.4. -/
  theory_9_4 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    IsotropicDirectionClaim ι E
  /-- 9.5. -/
  theory_9_5 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (f : E → ℝ) (x d : E) (a scale : ℝ), d ≠ 0 → 0 < scale →
    ((0 < a ∧ ∀ b : ℝ, 0 < b → f (x + a • d) ≤ f (x + b • d)) ↔
      (0 < a / scale ∧ ∀ b : ℝ, 0 < b →
        f (x + (a / scale) • (scale • d)) ≤ f (x + b • (scale • d)))) ∧
      x + (a / scale) • (scale • d) = x + a • d
  /-- 9.6. -/
  theory_9_6 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineExactRunClaim ι E
  /-- 9.8. -/
  theory_9_8 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineArmijoClaim ι E
  /-- 9.9. -/
  theory_9_9 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineStrongWolfeClaim ι E
  /-- 9.11. -/
  theory_9_11 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Type uS),
    ScalarProcedureCovarianceClaim ι E S
  /-- 9.13. -/
  theory_9_13 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E],
    CoordinateRateTransferClaim E
  /-- 9.14. -/
  theory_9_14 : ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E],
    FunctionComplexityTransferClaim E
  /-- A.5. -/
  theory_A_5 : ∀ (E : Type uE) (F : Type uF) (M : Type uM)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    GaussClaim E F M
  /-- A.6. -/
  theory_A_6 : ∀ (E : Type uE) (F : Type uF) (M : Type uM)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    WeingartenClaim E F M
  /-- A.10. -/
  theory_A_10 : ∀ (ι : Type uI) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M],
    AffineNormalExistenceClaim ι M
  /-- A.11. -/
  theory_A_11 : ∀ (ι : Type uI) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M],
    AffineDataCovarianceClaim ι M
  /-- A.12. -/
  theory_A_12 : ∀ (ι : Type uI) (M : Type uM) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M],
    EuclideanNormalClaim ι M
  /-- gradientBounds. -/
  gradientBounds : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    GradientBoundsClaim E
  /-- armijoRunExists. -/
  armijoRunExists : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ArmijoRunExistenceClaim E
  /-- wolfeRunExists. -/
  wolfeRunExists : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    StrongWolfeRunExistenceClaim E
  /-- tangentBound. -/
  tangentBound : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AnalyticTangentBoundClaim ι E
  /-- localArmijo. -/
  localArmijo : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    LocalUnitArmijoClaim ι E
  /-- localWolfe. -/
  localWolfe : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    LocalUnitStrongWolfeClaim ι E

end YAND
end
