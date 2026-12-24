import YAND

/-! Independent global convergence statements and algorithm instances.
These checks cover the global and PL convergence interfaces. -/

namespace GlobalValidation

theorem gradientBounds (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.GradientBoundsClaim E := YAND.Paper.gradient_bounds E

theorem globalArmijo (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : YAND.Paper.ArmijoGlobalClaim E :=
  YAND.Paper.armijo_global E

theorem runExists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.ArmijoRunExistenceClaim E := YAND.Paper.armijo_run_exists E

theorem plRate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.ArmijoPLRateClaim E := YAND.Paper.armijo_pl_rate E

theorem halfParameter {L c lower T G : ℝ} (hL : 0 < L) (ha : 0 < lower)
    (hG : 0 < G) (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    YAND.armijoConstant L c lower T G ≤ YAND.armijoConstant L (1 / 2) lower T G :=
  YAND.armijoConstant_le_half hL ha hG hc hc2

theorem halfRate {L lower T G μ : ℝ} (hL : 0 < L) :
    2 * μ * YAND.armijoConstant L (1 / 2) lower T G =
      μ * min (lower / G) (1 / (2 * L * (1 + T ^ 2))) :=
  YAND.armijo_rate_half hL


/-- The zero-gradient branch never calls the line search. -/
theorem stationaryRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.NormalizedArmijoRun (fun z : E => ‖z‖ ^ 2) (fun z => (2 : ℝ) • z)
      (fun _ => 0) (fun _ => 0) (fun _ => 1) (1 / 2) (1 / 4) 1 0 := by
  constructor
  · intros; rfl
  · intro k hk; simp at hk
  · intro k hk; simp at hk
  · intro k hk; simp at hk
  · intro k; rfl


end GlobalValidation

#print axioms GlobalValidation.gradientBounds
#print axioms GlobalValidation.globalArmijo
#print axioms GlobalValidation.runExists
#print axioms GlobalValidation.plRate
#print axioms GlobalValidation.stationaryRun
#print axioms GlobalValidation.halfParameter
#print axioms GlobalValidation.halfRate
