import YAND.Core.HybridRun
import YAND.Convergence.RatioArmijo
import Mathlib.Analysis.Convex.Strong

open Set Module Filter
open scoped ContDiff Topology InnerProductSpace
namespace YAND.Paper
set_option maxSynthPendingDepth 10

/-- Theorem 7.19. The hybrid Armijo policy gives a global rate and an eventual
    quadratic recurrence for every backtracking ratio strictly between zero and one. -/
def HybridArmijoClaim (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (f : E → ℝ) (mu : ℝ) (L : NNReal) (hdim : finrank ℝ E = Fintype.card ι + 1),
    ContDiff ℝ 3 f → StrongConvexOn univ mu f → 0 < mu → LipschitzWith L (gradient f) →
    ∀ initial ratio c : ℝ, 0 < initial → 0 < ratio → ratio < 1 → 0 < c → c < 1 / 2 →
    ∀ x0 : E,
    (∃ x : ℕ → E, x 0 = x0 ∧ HybridArmijoRun f hdim initial ratio c x) ∧
    ∃ z : E, (∀ y, f z ≤ f y) ∧ (∀ y, (∀ w, f y ≤ f w) → y = z) ∧ gradient f z = 0 ∧
      ∀ x : ℕ → E, x 0 = x0 → HybridArmijoRun f hdim initial ratio c x →
        (∀ k, gradient f (x k) = 0 → x k = z ∧ ∀ j, x (k + j) = z) ∧
        ∃ G T : ℝ, 0 < G ∧ 0 ≤ T ∧
          (∀ y, f y ≤ f x0 → ‖gradient f y‖ ≤ G ∧ ∀ hg : gradient f y ≠ 0,
            ‖analyticAffineDirection f y (gradient f y) hdim hg‖ ^ 2 ≤ 1 + T ^ 2) ∧
          let kap := hybridArmijoConstant L c initial ratio T G
          (0 < 2 * mu * kap ∧ 2 * mu * kap < 1) ∧
          (∀ k, kap * ‖gradient f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))) ∧
          (∀ k, f (x (k + 1)) - f z ≤ (1 - 2 * mu * kap) * (f (x k) - f z)) ∧
          (∀ k, f (x k) - f z ≤ (1 - 2 * mu * kap) ^ k * (f x0 - f z)) ∧
          (∀ k, ‖x k - z‖ ^ 2 ≤ (2 / mu) * (f x0 - f z) * (1 - 2 * mu * kap) ^ k) ∧
          Tendsto x atTop (𝓝 z) ∧
          ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k, N ≤ k →
            UnitAffineAccepted f hdim c (x k) ∧
            x (k + 1) = x k + scaledAffineDirection f hdim (x k) ∧
            ‖x (k + 1) - z‖ ≤ C * ‖x k - z‖ ^ 2

end YAND.Paper
