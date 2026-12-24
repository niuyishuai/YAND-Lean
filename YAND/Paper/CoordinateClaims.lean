import YAND.Core.FunctionTransport
import YAND.AffineGeometry.SingularValue
import YAND.Core.LineSearch

open Filter
open scoped Topology
namespace YAND.Paper
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- Corollary 9.13 for actual corresponding sequences, with the standard least singular value. -/
def CoordinateRateTransferClaim : Prop :=
  ∀ (B : E ≃L[ℝ] E) (φ f : E → ℝ) (q g : E → E) (x y : ℕ → E),
    f = φ ∘ B → HasGradientFieldOn f g Set.univ → HasGradientFieldOn φ q Set.univ →
    BddBelow (Set.range φ) → (∀ k, y k = B (x k)) →
    sInf (Set.range f) = sInf (Set.range φ) ∧
    (∀ k, f (x k) - sInf (Set.range f) = φ (y k) - sInf (Set.range φ)) ∧
    (∀ a : ℕ → ℝ, (∀ k, φ (y k) - sInf (Set.range φ) ≤ a k) →
      ∀ k, f (x k) - sInf (Set.range f) ≤ a k) ∧
    (∀ z, Tendsto y atTop (𝓝 z) → Tendsto x atTop (𝓝 (B.symm z))) ∧
    (∀ z C k, ‖y (k+1) - z‖ ≤ C * ‖y k - z‖^2 →
      ‖x (k+1) - B.symm z‖ ≤ ‖(B.symm : E →L[ℝ] E)‖ * C *
        ‖(B : E →L[ℝ] E)‖^2 * ‖x k - B.symm z‖^2) ∧
    (∀ z C k, ‖y (k+1) - z‖ ≤ C * ‖y k - z‖^2 →
      ‖B (x (k+1) - B.symm z)‖ ≤ C * ‖B (x k - B.symm z)‖^2) ∧
    (∀ k, leastSingularValue B * ‖q (y k)‖ ≤ ‖g (x k)‖ ∧
      ‖g (x k)‖ ≤ ‖(B : E →L[ℝ] E)‖ * ‖q (y k)‖) ∧
    (Tendsto (fun k => ‖q (y k)‖) atTop (𝓝 0) → Tendsto (fun k => ‖g (x k)‖) atTop (𝓝 0)) ∧
    (∀ z w r, ‖B (w - B.symm z)‖ < r ↔ ‖B w - z‖ < r)

end YAND.Paper
