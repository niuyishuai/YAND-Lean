import YAND.Paper.DescentClaims
namespace YAND.Paper
open Module Submodule
open scoped InnerProductSpace ContDiff

theorem affine_normal_descent (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    AffineNormalDescentClaim ι E := by
  intro hdim f z g hf hgrad hg hH
  refine ⟨?_, levelAffineNormalLine_graphWitness hdim hf hgrad hg hH,
    mem_span_singleton_self _, analyticAffineDirection_normalComponent f z g hdim hg,
    analyticAffineDirection_inner f z g hdim hg, ?_, ?_, ?_⟩
  · intro b hb
    exact analyticAffineDirection_eq_inFrame hdim hf hgrad hg hH b hb
  · rw [analyticAffineDirection_inner]
    exact neg_lt_zero.mpr (norm_pos_iff.mpr hg)
  · intro v hv
    exact levelAffineNormalLine_uniqueRepresentative f z g hdim hg v hv
  · intro a
    exact analyticAffineDirection_smul_descent_iff f z g hdim hg a

end YAND.Paper
