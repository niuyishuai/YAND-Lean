import YAND

open Filter
open scoped Topology
namespace WolfeValidation

theorem angle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.AngleClaim E := YAND.Paper.angle_bound E

theorem global (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.StrongWolfeGlobalClaim E := YAND.Paper.strongWolfe_global E

theorem runExists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    YAND.Paper.StrongWolfeRunExistenceClaim E := YAND.Paper.strongWolfe_run_exists E

/-- The angle really is the standard cosine of the negative-gradient angle. -/
theorem collinearAngle : YAND.descentCosine (1 : ℝ) (-1) = 1 := by
  norm_num [YAND.descentCosine_eq]

theorem zeroGradientWeight (d : ℝ) : YAND.descentCosine (0 : ℝ) d ^ 2 * ‖(0 : ℝ)‖^2 = 0 := by
  simp

/-- This accepted strong-Wolfe step reaches the true quadratic minimizer. -/
theorem quadraticStep : YAND.StrongWolfe (fun z : ℝ => ‖z‖^2) (fun z => 2*z)
    1 (-1) 1 (1/4) (1/2) := by
  norm_num [YAND.StrongWolfe, YAND.Armijo]

theorem stationaryRun : YAND.WolfeRun (fun z : ℝ => ‖z‖^2) (fun z => 2*z)
    (fun _ => 0) (fun _ => 0) (1/4) (1/2) := by
  constructor
  · intros; rfl
  · intro k hk; simp at hk
  · intro k hk; simp at hk


/-- The finite-K gate checks an actual minimizer index as well as the bound. -/
theorem bestIterate {v q : ℕ → ℝ} {κ b : ℝ} (hκ : 0 < κ)
    (hq : ∀ k, 0 ≤ q k) (hb : ∀ k, b ≤ v k)
    (hd : ∀ k, κ * q k ^ 2 ≤ v k - v (k+1)) {K : ℕ} (hK : 0 < K) :
    ∃ j < K, (∀ i < K, q j ≤ q i) ∧ q j ≤ Real.sqrt ((v 0-b)/κ) / Real.sqrt K :=
  YAND.best_iterate_of_decrease hκ hq hb hd hK

end WolfeValidation

#print axioms WolfeValidation.angle
#print axioms WolfeValidation.global
#print axioms WolfeValidation.runExists
#print axioms WolfeValidation.collinearAngle
#print axioms WolfeValidation.zeroGradientWeight
#print axioms WolfeValidation.quadraticStep
#print axioms WolfeValidation.stationaryRun
#print axioms WolfeValidation.bestIterate
