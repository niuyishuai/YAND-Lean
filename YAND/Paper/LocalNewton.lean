import YAND.Paper.LocalNewtonClaims
import YAND.Convergence.ScaledNewtonAsymptotics
open Module
open scoped ContDiff
namespace YAND.Paper

theorem scaled_newton_coincidence (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ScaledNewtonCoincidenceClaim ι E := by
  intro f z hdim hf hg hpos
  obtain ⟨hd, he, hp, hc⟩ := scaledAffineDirection_local_asymptotics hdim hf hg hpos
  exact ⟨hd, he, hp, scaledAffineDirection_of_stationary f hdim z hg, hc⟩

end YAND.Paper
