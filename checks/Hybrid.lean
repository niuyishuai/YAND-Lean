import YAND

open YAND Set Module Filter
open scoped ContDiff Topology InnerProductSpace
namespace HybridValidation
set_option maxSynthPendingDepth 10

theorem theorem719 (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Paper.HybridArmijoClaim ι E := Paper.hybrid_armijo ι E

theorem quarterRatioFirst : FirstArmijoIndex (fun x : ℝ => ‖x‖ ^ 2)
    (fun x => (2 : ℝ) • x) 1 (-1) 4 (1 / 4) (1 / 4) 1 := by
  constructor
  · norm_num [Armijo, backtrackingStep, inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    norm_num [Armijo, backtrackingStep, inner_smul_left, inner_neg_right,
      real_inner_self_eq_norm_sq]


theorem stationaryContinuation (ι E : Type*) [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (hdim : finrank ℝ E = Fintype.card ι + 1) (initial ratio c : ℝ)
    (x : ℕ → E) (h : HybridArmijoRun f hdim initial ratio c x)
    (hg : gradient f (x 0) = 0) : ∀ k, x k = x 0 := by
  intro k
  simpa using h.stationary_tail hg k

end HybridValidation
#print axioms HybridValidation.theorem719
#print axioms HybridValidation.quarterRatioFirst
#print axioms HybridValidation.stationaryContinuation
