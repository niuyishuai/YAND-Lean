import YAND
open scoped InnerProductSpace ContDiff
namespace AffineSearchValidation
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem theorem97 : YAND.Paper.AffineArmijoClaim ι E :=
  YAND.Paper.affine_armijo ι E

theorem theorem98 : YAND.Paper.AffineStrongWolfeClaim ι E :=
  YAND.Paper.affine_strongWolfe ι E

omit [FiniteDimensional ℝ E] in
/-- Stopping correspondence is proved from actual derivatives, including the stationary branch. -/
theorem exactStopping (B : E ≃L[ℝ] E) (f : E → ℝ) (g q : E → E)
    (hg : YAND.HasGradientFieldOn (f ∘ B) g Set.univ)
    (hq : YAND.HasGradientFieldOn f q Set.univ) (x : E) :
    g x = 0 ↔ q (B x) = 0 := YAND.gradient_comp_zero_iff B hg hq x

end AffineSearchValidation
#print axioms AffineSearchValidation.theorem97
#print axioms AffineSearchValidation.theorem98
#print axioms AffineSearchValidation.exactStopping
