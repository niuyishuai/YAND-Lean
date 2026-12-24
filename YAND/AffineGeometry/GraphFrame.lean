import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangent injection of a graph with differential `p`. -/
def graphTangent (p : E →L[ℝ] ℝ) : E →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.id ℝ E).prod p

/-- The graph conormal; this is not an orthogonal projection. -/
def graphConormal (p : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ E ℝ - p.comp (ContinuousLinearMap.fst ℝ E ℝ)

@[simp] theorem graphTangent_apply (p : E →L[ℝ] ℝ) (v : E) :
    graphTangent p v = (v, p v) := rfl

@[simp] theorem graphConormal_apply (p : E →L[ℝ] ℝ) (w : E × ℝ) :
    graphConormal p w = w.2 - p w.1 := rfl

@[simp] theorem graphConormal_tangent (p : E →L[ℝ] ℝ) (v : E) :
    graphConormal p (graphTangent p v) = 0 := by simp

theorem graphTangent_injective (p : E →L[ℝ] ℝ) :
    Function.Injective (graphTangent p) := by
  intro u v h
  exact congrArg Prod.fst h

theorem hasFDerivAt_graph {ψ : E → ℝ} {x : E} {p : E →L[ℝ] ℝ}
    (hψ : HasFDerivAt ψ p x) :
    HasFDerivAt (fun u => (u, ψ u)) (graphTangent p) x :=
  (hasFDerivAt_id x).prodMk hψ

theorem graphConormal_eq_zero_iff (p : E →L[ℝ] ℝ) (w : E × ℝ) :
    graphConormal p w = 0 ↔ ∃ v : E, graphTangent p v = w := by
  constructor
  · intro hw
    refine ⟨w.1, ?_⟩
    ext
    · rfl
    · exact (sub_eq_zero.mp hw).symm
  · rintro ⟨v, rfl⟩
    simp

/-- The coefficient in a transversal decomposition is forced by the conormal. -/
theorem graph_transversal_coefficient (p : E →L[ℝ] ℝ) {ξ w : E × ℝ}
    (hξ : graphConormal p ξ ≠ 0) {v : E} {c : ℝ}
    (he : graphTangent p v + c • ξ = w) :
    c = graphConormal p w / graphConormal p ξ := by
  have hc := congrArg (graphConormal p) he
  rw [map_add, map_smul, graphConormal_tangent, zero_add, smul_eq_mul] at hc
  exact (eq_div_iff hξ).2 hc

theorem graph_transversal_decomposition (p : E →L[ℝ] ℝ) {ξ : E × ℝ}
    (hξ : graphConormal p ξ ≠ 0) (w : E × ℝ) :
    graphTangent p (w.1 - (graphConormal p w / graphConormal p ξ) • ξ.1) +
      (graphConormal p w / graphConormal p ξ) • ξ = w := by
  apply Prod.ext
  · change w.1 - (graphConormal p w / graphConormal p ξ) • ξ.1 +
      (graphConormal p w / graphConormal p ξ) • ξ.1 = w.1
    exact sub_add_cancel _ _
  · change p (w.1 - (graphConormal p w / graphConormal p ξ) • ξ.1) +
      (graphConormal p w / graphConormal p ξ) * ξ.2 = w.2
    rw [map_sub, map_smul, smul_eq_mul]
    have he := div_mul_cancel₀ (graphConormal p w) hξ
    simp only [graphConormal_apply] at he ⊢
    nlinarith

theorem graph_transversal_unique (p : E →L[ℝ] ℝ) {ξ : E × ℝ}
    (hξ : graphConormal p ξ ≠ 0) (w : E × ℝ) :
    ∃! q : E × ℝ, graphTangent p q.1 + q.2 • ξ = w := by
  refine ⟨(w.1 - (graphConormal p w / graphConormal p ξ) • ξ.1,
    graphConormal p w / graphConormal p ξ), graph_transversal_decomposition p hξ w, ?_⟩
  intro q hq
  have hc := graph_transversal_coefficient p hξ hq
  apply Prod.ext
  · have he := congrArg Prod.fst hq
    change q.1 + q.2 • ξ.1 = w.1 at he
    change q.1 = w.1 - (graphConormal p w / graphConormal p ξ) • ξ.1
    rw [← hc]
    exact eq_sub_iff_add_eq.mpr he
  · exact hc

end YAND
