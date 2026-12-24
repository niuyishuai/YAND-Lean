import YAND.Analysis.SphereNormalization
import YAND.Paper.SphereMomentClaims
open MeasureTheory Metric
namespace YAND.Paper

theorem sphere_fourthMoment : SphereFourthMomentClaim := by
  intro n hn i a b c
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  simpa only [sphereFourthMoment, e, EuclideanSpace.basisFun_inner,
    OrthonormalBasis.inner_eq_ite, Fintype.card_fin] using
    sphereFourthMoment_formula e (e i) (e a) (e b) (e c)

end YAND.Paper
