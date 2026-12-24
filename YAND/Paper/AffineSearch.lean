import YAND.Paper.AffineSearchClaims
import YAND.Core.AffineSearch
import YAND.AffineGeometry.LevelDirectionCovariance

namespace YAND.Paper
variable (ι E : Type*) [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem affine_armijo : AffineArmijoClaim ι E := by
  intro hdim B _hdet f g q x hf hg hq hgn hqn hHg hHq
  obtain ⟨τ, hτ, hd⟩ := analyticAffineDirection_covariant hdim B hf
    (hg x (Set.mem_univ _)) (hq (B x) (Set.mem_univ _)) hgn hqn hHg hHq
  refine ⟨τ, hτ, hd, affine_search_step B hd x, armijo_affine_iff B hg hq hτ hd,
    firstArmijoIndex_affine_iff B hg hq hτ hd, armijo_budget_failure_affine_iff B hg hq hτ hd, ?_⟩
  intro initial ratio c m n hm hn
  have hm' := (firstArmijoIndex_affine_iff B hg hq hτ hd initial ratio c m).mp hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hn.2 m h hm'.1
  · exact hm'.2 n h hn.1

theorem affine_strongWolfe : AffineStrongWolfeClaim ι E := by
  intro hdim B _hdet f g q x hf hg hq hgn hqn hHg hHq
  obtain ⟨τ, hτ, hd⟩ := analyticAffineDirection_covariant hdim B hf
    (hg x (Set.mem_univ _)) (hq (B x) (Set.mem_univ _)) hgn hqn hHg hHq
  exact ⟨τ, hτ, hd, affine_search_step B hd x, strongWolfe_affine_iff B hg hq hτ hd⟩

end YAND.Paper
