import YAND

namespace TransferValidation

theorem complexityTransfer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    YAND.Paper.FunctionComplexityTransferClaim E :=
  YAND.Paper.function_complexity_transfer E

/-- A concrete positive-gap logarithmic threshold, with no numerical approximation to e. -/
theorem exponentialBudget : (1 - (1/2 : ℝ))^2 * Real.exp 1 ≤ 1 := by
  apply YAND.geometric_le_tolerance (by norm_num) (by norm_num) (by norm_num)
    (Real.one_lt_exp_iff.mpr (by norm_num))
  norm_num [Real.log_exp]

/-- A nontrivial invertible coordinate change preserves the actual infimum and gaps. -/
theorem doublingGaps (x : ℕ → ℝ) (k : ℕ) :
    (2 * x k)^2 - sInf (Set.range (fun z : ℝ => (2*z)^2)) =
      (2 * x k)^2 - sInf (Set.range (fun z : ℝ => z^2)) := by
  exact YAND.corresponding_function_gaps (Equiv.mulLeft₀ (2 : ℝ) (by norm_num))
    (fun z : ℝ => z^2) rfl (fun _ => rfl) k

end TransferValidation

#print axioms TransferValidation.complexityTransfer
#print axioms TransferValidation.exponentialBudget
#print axioms TransferValidation.doublingGaps
