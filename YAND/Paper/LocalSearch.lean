import YAND.Paper.LocalSearchClaims
import YAND.Convergence.LocalWolfe
open Module
namespace YAND.Paper

theorem local_unit_armijo (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LocalUnitArmijoClaim ι E := by
  intro f z hdim hf hg hpos sigma hs0 hs1
  exact Metric.mem_nhds_iff.mp (scaledAffineDirection_eventually_unit_armijo hdim hf hg hpos hs0 hs1)

theorem local_unit_strongWolfe (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    LocalUnitStrongWolfeClaim ι E := by
  intro f z hdim hf hg hpos c1 c2 hc1 hch hc12 hc2
  exact Metric.mem_nhds_iff.mp (scaledAffineDirection_eventually_unit_strongWolfe hdim hf hg hpos hc1 hch hc12 hc2)

end YAND.Paper
