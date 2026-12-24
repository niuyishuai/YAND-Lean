import YAND
namespace ScalarRunValidation
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem theorem95 : YAND.Paper.AffineExactRunClaim ι E :=
  YAND.Paper.affine_exactRun ι E

theorem theorem910 (S : Type*) : YAND.Paper.ScalarProcedureCovarianceClaim ι E S :=
  YAND.Paper.scalarProcedure_covariance ι E S

/-- A genuine function-value query determines the next branch. -/
noncomputable def oneQuery : YAND.ScalarSearchProcedure ℝ := by
  classical
  exact { decide := fun s => if s = 0 then .query 1 else if s < 0 then .accept (1/2) else .failure
          observe := fun _ _ value _ => value }

theorem zeroBudget : YAND.scalarSearchResult oneQuery (fun t : ℝ => -t) 0 0 = .limit := by
  norm_num [YAND.scalarSearchResult, YAND.scalarSearchTrace, oneQuery]

theorem queryThenAccept : YAND.scalarSearchResult oneQuery (fun t : ℝ => -t) 0 1 = .accepted (1/2) := by
  norm_num [YAND.scalarSearchResult, YAND.scalarSearchTrace, YAND.scalarSearchTransition, oneQuery]

theorem queryThenFail : YAND.scalarSearchResult oneQuery (fun t : ℝ => t) 0 1 = .failure := by
  norm_num [YAND.scalarSearchResult, YAND.scalarSearchTrace, YAND.scalarSearchTransition, oneQuery]

end ScalarRunValidation
#print axioms ScalarRunValidation.theorem95
#print axioms ScalarRunValidation.theorem910
#print axioms ScalarRunValidation.zeroBudget
#print axioms ScalarRunValidation.queryThenAccept
#print axioms ScalarRunValidation.queryThenFail
