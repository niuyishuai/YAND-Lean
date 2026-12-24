import YAND.Paper.LocalIterationClaims
import YAND.Convergence.LocalIteration
open Module
namespace YAND.Paper

theorem local_quadratic_iteration (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LocalQuadraticIterationClaim ι E := by
  intro f z hdim hf hg hpos K hK
  obtain ⟨r, C, hr, hC, h⟩ := scaledAffineDirection_local_quadratic hdim hf hg hpos hK
  exact ⟨r, C, hr, hC, fun x lam hx hu _ hl => h x lam hx hu hl⟩

end YAND.Paper
