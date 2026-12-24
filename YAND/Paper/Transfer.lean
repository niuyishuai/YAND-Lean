import YAND.Paper.TransferClaims
import YAND.Convergence.FunctionComplexity

namespace YAND.Paper
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem function_complexity_transfer : FunctionComplexityTransferClaim E := by
  intro B φ f x y θ hf hb hxy hθ hθ1 Δ hrate
  have hi : sInf (Set.range f) = sInf (Set.range φ) := by
    rw [hf]
    exact infimum_comp_equiv B.toEquiv φ
  have hg (k : ℕ) : f (x k) - sInf (Set.range f) = φ (y k) - sInf (Set.range φ) :=
    corresponding_function_gaps B.toEquiv φ hf hxy k
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (csInf_le hb ⟨y 0, rfl⟩)
  refine ⟨hΔ, hi, hg, fun k => (hg k).trans_le (hrate k), ?_⟩
  intro ε hε
  constructor
  · intro hΔ
    exact (hg 0).trans_le hΔ
  · intro hΔ k hk
    exact ((hg k).trans_le (hrate k)).trans (geometric_le_tolerance hθ hθ1 hε hΔ hk)

end YAND.Paper
