import YAND.Paper.ScalarRunClaims
namespace YAND.Paper
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem affine_exactRun : AffineExactRunClaim ι E := by
  intro hdim B _hdet f g q x a hg hq hf hHg hHq hx
  refine ⟨analyticExactRun_affine hdim B hf hg hq hHg hHq hx, ?_⟩
  intro y b hy h0
  exact ⟨analyticExactRun_correspond_of_unique hdim B hf hg hq hHg hHq hx hy h0,
    analyticExactRun_correspond_of_coupled hdim B hf hg hq hHg hHq hx hy h0⟩

theorem scalarProcedure_covariance (S : Type*) : ScalarProcedureCovarianceClaim ι E S := by
  intro hdim B _hdet f g q P budget s₀ hg hq hf hHg hHq
  have hm := scalarYANDRun_covariant hdim B P budget s₀ hg hq hf hHg hHq
  intro k
  dsimp only
  rw [← hm k]
  refine ⟨rfl, gradient_comp_zero_iff B hg hq _, ?_, ?_⟩
  · intro hgn
    exact hasDerivAt_normalizedAffineRay (f ∘ B) g hdim _ hgn (hg _ (Set.mem_univ _))
  · intro n
    exact scalarSearch_same_oracle P (normalizedAffine_ray_eq hdim B (hf k) hg hq (hHg k) (hHq k))
      (scalarYANDRun (f ∘ B) g hdim P budget s₀ k).scalarState n

end YAND.Paper
