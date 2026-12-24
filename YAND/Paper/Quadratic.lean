import YAND.Paper.QuadraticClaims
open Module
open scoped InnerProductSpace ContDiff
namespace YAND.Paper

theorem quadratic_affine_normal (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    QuadraticAffineNormalClaim ι E := by
  intro A hA hpos b c x hdim hg
  refine ⟨quadraticPotential_hasFDerivAt A hA b c x, ?_,
    quadraticPotential_tangent_nondegenerate A hA hpos b c x (A x + b),
    ‖A x + b‖ / ⟪A x + b, (positiveOperatorEquiv A hpos).symm (A x + b)⟫_ℝ,
    div_pos (norm_pos_iff.mpr hg) (positiveOperator_inverse_inner_pos A hpos hg),
    quadraticPotential_affineDirection A hA hpos b c x hdim hg⟩
  intro u v
  rw [quadraticPotential_secondFDeriv A hA]
  rfl

theorem quadratic_exact_step (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    QuadraticExactStepClaim ι E := by
  intro A hA hpos b c x hdim hg
  obtain ⟨_, _, _, lam, hlam, hd⟩ := quadratic_affine_normal ι E A hA hpos b c x hdim hg
  rw [quadraticPotential_newton_to_minimizer] at hd
  obtain ⟨hm, hu⟩ := quadraticPotential_minimizer A hA hpos b c
  have he := exactRayStep_to_uniqueMinimum hm (fun y hy => (hu y).mp hy) hlam hd
  exact ⟨hm, hu, lam⁻¹, inv_pos.mpr hlam, he.1, he.2 _ he.1, he.2⟩

end YAND.Paper

