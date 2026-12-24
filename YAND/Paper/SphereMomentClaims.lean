import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory Metric
namespace YAND.Paper

/-- Lemma 2.3: actual surface integrals in every positive dimension. -/
def SphereFourthMomentClaim : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ i a b c : Fin n,
    (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (θ : EuclideanSpace ℝ (Fin n)) i * (θ : EuclideanSpace ℝ (Fin n)) a *
      (θ : EuclideanSpace ℝ (Fin n)) b * (θ : EuclideanSpace ℝ (Fin n)) c
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ /
          ((n : ℝ) * ((n : ℝ) + 2)) *
        ((if i = a then 1 else 0) * (if b = c then 1 else 0) +
         (if i = b then 1 else 0) * (if a = c then 1 else 0) +
         (if i = c then 1 else 0) * (if a = b then 1 else 0))

end YAND.Paper
