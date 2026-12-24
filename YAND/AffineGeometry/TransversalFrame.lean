import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The direct-sum frame map; its two summands need not be orthogonal. -/
def transversalMap (L : E →L[ℝ] F) (ξ : F) : E × ℝ →L[ℝ] F :=
  L.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight ξ)

@[simp] theorem transversalMap_apply (L : E →L[ℝ] F) (ξ : F) (q : E × ℝ) :
    transversalMap L ξ q = L q.1 + q.2 • ξ := rfl

/-- A transversal together with the precise direct-sum condition. -/
structure AffineTransversal (L : E →L[ℝ] F) where
  vector : F
  bijective : Function.Bijective (transversalMap L vector)

namespace AffineTransversal
variable [CompleteSpace E] [CompleteSpace F] {L : E →L[ℝ] F} (t : AffineTransversal L)

noncomputable def equiv : (E × ℝ) ≃L[ℝ] F :=
  ContinuousLinearEquiv.ofBijective (transversalMap L t.vector)
    (LinearMap.ker_eq_bot.mpr t.bijective.1) (LinearMap.range_eq_top.mpr t.bijective.2)

@[simp] theorem equiv_apply (q : E × ℝ) : t.equiv q = L q.1 + q.2 • t.vector := rfl

noncomputable def tangentProjection : F →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp t.equiv.symm.toContinuousLinearMap

noncomputable def conormal : F →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp t.equiv.symm.toContinuousLinearMap

theorem inverse_tangent (v : E) : t.equiv.symm (L v) = (v, 0) := by
  simpa using t.equiv.symm_apply_apply (v, 0)

theorem inverse_vector : t.equiv.symm t.vector = (0, 1) := by
  simpa using t.equiv.symm_apply_apply (0, 1)

@[simp] theorem tangentProjection_tangent (v : E) : t.tangentProjection (L v) = v := by
  change (t.equiv.symm (L v)).1 = v
  rw [t.inverse_tangent]

@[simp] theorem conormal_tangent (v : E) : t.conormal (L v) = 0 := by
  change (t.equiv.symm (L v)).2 = 0
  rw [t.inverse_tangent]

@[simp] theorem tangentProjection_vector : t.tangentProjection t.vector = 0 := by
  change (t.equiv.symm t.vector).1 = 0
  rw [t.inverse_vector]

@[simp] theorem conormal_vector : t.conormal t.vector = 1 := by
  change (t.equiv.symm t.vector).2 = 1
  rw [t.inverse_vector]

theorem decomposition (w : F) :
    L (t.tangentProjection w) + t.conormal w • t.vector = w :=
  t.equiv.apply_symm_apply w

theorem decomposition_unique (w : F) :
    ∃! q : E × ℝ, L q.1 + q.2 • t.vector = w := by
  refine ⟨t.equiv.symm w, t.decomposition w, ?_⟩
  intro q hq
  apply t.equiv.injective
  simpa using hq

include t in
theorem tangent_injective : Function.Injective L := by
  intro u v huv
  have h := congrArg t.tangentProjection huv
  simpa using h

theorem vector_not_mem_range : t.vector ∉ Set.range L := by
  rintro ⟨v, hv⟩
  have h := congrArg t.conormal hv
  simp at h

end AffineTransversal
end YAND

namespace YAND
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem transversalMap_injective {L : E →L[ℝ] F} (hL : Function.Injective L)
    {ξ : F} (hξ : ξ ∉ Set.range L) : Function.Injective (transversalMap L ξ) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro q hq
  have he : L q.1 + q.2 • ξ = 0 := hq
  have hc : q.2 = 0 := by
    by_contra hn
    have hm : q.2 • ξ ∈ LinearMap.range L.toLinearMap := by
      refine ⟨-q.1, ?_⟩
      change L (-q.1) = q.2 • ξ
      rw [map_neg, eq_neg_of_add_eq_zero_left he, neg_neg]
    exact hξ ((LinearMap.range L.toLinearMap).smul_mem_iff hn |>.mp hm)
  rw [hc, zero_smul, add_zero] at he
  have hu : q.1 = 0 := hL (by simpa using he)
  change q = (0, 0)
  exact Prod.ext hu hc

/-- In codimension one, the usual immersion and transversality conditions give the full frame. -/
def AffineTransversal.ofCodimensionOne [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Injective L) (ξ : F) (hξ : ξ ∉ Set.range L)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) : AffineTransversal L where
  vector := ξ
  bijective := by
    have hi := transversalMap_injective hL hξ
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
    simpa using hdim.symm

end YAND
