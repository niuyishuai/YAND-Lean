import YAND

open scoped Manifold ContDiff
section
universe uI uE uF uM uS
namespace FullPaperValidation
open YAND.Paper

/-- Independent projection check for 2.2. -/
theorem checked_theory_2_2 : SliceCentroidClaim :=
  YAND.main_theorem.{0, 0, 0, 0, 0}.theory_2_2
#print axioms checked_theory_2_2

/-- Independent projection check for 2.3. -/
theorem checked_theory_2_3 : SphereFourthMomentClaim :=
  YAND.main_theorem.{0, 0, 0, 0, 0}.theory_2_3
#print axioms checked_theory_2_3

/-- Independent projection check for 3.1. -/
theorem checked_theory_3_1 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    QuadraticAffineNormalClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_3_1
#print axioms checked_theory_3_1

/-- Independent projection check for 3.2. -/
theorem checked_theory_3_2 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    QuadraticExactStepClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_3_2
#print axioms checked_theory_3_2

/-- Independent projection check for 4.1. -/
theorem checked_theory_4_1 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineNormalDescentClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_4_1
#print axioms checked_theory_4_1

/-- Independent projection check for 7.3. -/
theorem checked_theory_7_3 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    AngleClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_3
#print axioms checked_theory_7_3

/-- Independent projection check for 7.4. -/
theorem checked_theory_7_4 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ArmijoLemmaClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_4
#print axioms checked_theory_7_4

/-- Independent projection check for 7.5. -/
theorem checked_theory_7_5 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ArmijoGlobalClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_5
#print axioms checked_theory_7_5

/-- Independent projection check for 7.6. -/
theorem checked_theory_7_6 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ArmijoStrongConvexClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_6
#print axioms checked_theory_7_6

/-- Independent projection check for 7.8. -/
theorem checked_theory_7_8 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ArmijoPLRateClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_8
#print axioms checked_theory_7_8

/-- Independent projection check for 7.9. -/
theorem checked_theory_7_9 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    StrongWolfeGlobalClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_9
#print axioms checked_theory_7_9

/-- Independent projection check for 7.11. -/
theorem checked_theory_7_11 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ExactDecreaseClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_11
#print axioms checked_theory_7_11

/-- Independent projection check for 7.12. -/
theorem checked_theory_7_12 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ExactPLRateClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_12
#print axioms checked_theory_7_12

/-- Independent projection check for 7.13. -/
theorem checked_theory_7_13 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ExactComparisonClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_7_13
#print axioms checked_theory_7_13

/-- Independent projection check for 7.15. -/
theorem checked_theory_7_15 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ScaledNewtonCoincidenceClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_7_15
#print axioms checked_theory_7_15

/-- Independent projection check for 7.16. -/
theorem checked_theory_7_16 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    LocalQuadraticIterationClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_7_16
#print axioms checked_theory_7_16

/-- Independent projection check for 7.19. -/
theorem checked_theory_7_19 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    HybridArmijoClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_7_19
#print axioms checked_theory_7_19

/-- Independent projection check for the level sets, derivatives, tangents and ordinary centroids. -/
theorem checked_theory_9_1 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], GeometricCorrespondencesClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_9_1
#print axioms checked_theory_9_1

/-- Independent projection check for 9.2. -/
theorem checked_theory_9_2 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    DirectionCovarianceClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_9_2
#print axioms checked_theory_9_2

/-- Independent projection check for 9.4. -/
theorem checked_theory_9_4 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    IsotropicDirectionClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_9_4
#print axioms checked_theory_9_4

/-- Independent projection check for 9.5. -/
theorem checked_theory_9_5 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (f : E → ℝ) (x d : E) (a scale : ℝ), d ≠ 0 → 0 < scale →
    ((0 < a ∧ ∀ b : ℝ, 0 < b → f (x + a • d) ≤ f (x + b • d)) ↔
      (0 < a / scale ∧ ∀ b : ℝ, 0 < b →
        f (x + (a / scale) • (scale • d)) ≤ f (x + b • (scale • d)))) ∧
      x + (a / scale) • (scale • d) = x + a • d :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_9_5
#print axioms checked_theory_9_5

/-- Independent projection check for 9.6. -/
theorem checked_theory_9_6 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineExactRunClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_9_6
#print axioms checked_theory_9_6

/-- Independent projection check for 9.8. -/
theorem checked_theory_9_8 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineArmijoClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_9_8
#print axioms checked_theory_9_8

/-- Independent projection check for 9.9. -/
theorem checked_theory_9_9 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AffineStrongWolfeClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.theory_9_9
#print axioms checked_theory_9_9

/-- Independent projection check for 9.11. -/
theorem checked_theory_9_11 : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Type uS),
    ScalarProcedureCovarianceClaim ι E S :=
  YAND.main_theorem.{uI, uE, 0, 0, uS}.theory_9_11
#print axioms checked_theory_9_11

/-- Independent projection check for 9.13. -/
theorem checked_theory_9_13 : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E],
    CoordinateRateTransferClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_9_13
#print axioms checked_theory_9_13

/-- Independent projection check for 9.14. -/
theorem checked_theory_9_14 : ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E],
    FunctionComplexityTransferClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.theory_9_14
#print axioms checked_theory_9_14

/-- Independent projection check for A.5. -/
theorem checked_theory_A_5 : ∀ (E : Type uE) (F : Type uF) (M : Type uM)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    GaussClaim E F M :=
  YAND.main_theorem.{0, uE, uF, uM, 0}.theory_A_5
#print axioms checked_theory_A_5

/-- Independent projection check for A.6. -/
theorem checked_theory_A_6 : ∀ (E : Type uE) (F : Type uF) (M : Type uM)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    WeingartenClaim E F M :=
  YAND.main_theorem.{0, uE, uF, uM, 0}.theory_A_6
#print axioms checked_theory_A_6

/-- Independent projection check for A.10. -/
theorem checked_theory_A_10 : ∀ (ι : Type uI) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M],
    AffineNormalExistenceClaim ι M :=
  YAND.main_theorem.{uI, 0, 0, uM, 0}.theory_A_10
#print axioms checked_theory_A_10

/-- Independent projection check for A.11. -/
theorem checked_theory_A_11 : ∀ (ι : Type uI) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M],
    AffineDataCovarianceClaim ι M :=
  YAND.main_theorem.{uI, 0, 0, uM, 0}.theory_A_11
#print axioms checked_theory_A_11

/-- Independent projection check for A.12. -/
theorem checked_theory_A_12 : ∀ (ι : Type uI) (M : Type uM) [Fintype ι] [DecidableEq ι]
    [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M],
    EuclideanNormalClaim ι M :=
  YAND.main_theorem.{uI, 0, 0, uM, 0}.theory_A_12
#print axioms checked_theory_A_12

/-- Independent projection check for gradientBounds. -/
theorem checked_gradientBounds : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    GradientBoundsClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.gradientBounds
#print axioms checked_gradientBounds

/-- Independent projection check for armijoRunExists. -/
theorem checked_armijoRunExists : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ArmijoRunExistenceClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.armijoRunExists
#print axioms checked_armijoRunExists

/-- Independent projection check for wolfeRunExists. -/
theorem checked_wolfeRunExists : ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    StrongWolfeRunExistenceClaim E :=
  YAND.main_theorem.{0, uE, 0, 0, 0}.wolfeRunExists
#print axioms checked_wolfeRunExists

/-- Independent projection check for tangentBound. -/
theorem checked_tangentBound : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    AnalyticTangentBoundClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.tangentBound
#print axioms checked_tangentBound

/-- Independent projection check for localArmijo. -/
theorem checked_localArmijo : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    LocalUnitArmijoClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.localArmijo
#print axioms checked_localArmijo

/-- Independent projection check for localWolfe. -/
theorem checked_localWolfe : ∀ (ι : Type uI) (E : Type uE) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    LocalUnitStrongWolfeClaim ι E :=
  YAND.main_theorem.{uI, uE, 0, 0, 0}.localWolfe
#print axioms checked_localWolfe

end FullPaperValidation
end

theorem checkedMain : YAND.Target := YAND.main_theorem
#print axioms YAND.main_theorem
#print axioms checkedMain
