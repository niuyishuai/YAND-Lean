import YAND.Core.LineSearch
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
Corollary 9.13 transfers convergence rates between corresponding sequences.
This module gives the coordinate formulas for gradients, limits and
quadratic error estimates, assuming the iterates correspond.
-/

open Filter
open scoped Topology
namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gradient_comp_equiv [CompleteSpace E] (B : E ≃L[ℝ] E) {φ f : E → ℝ} {g q : E → E}
    (hf : HasGradientFieldOn f g Set.univ) (hφ : HasGradientFieldOn φ q Set.univ)
    (he : f = φ ∘ B) (x : E) :
    g x = (B : E →L[ℝ] E).adjoint (q (B x)) := by
  apply ext_inner_right ℝ
  intro v
  have hd := hf x (Set.mem_univ _)
  rw [he] at hd
  have hc := (hφ (B x) (Set.mem_univ _)).comp x (B : E →L[ℝ] E).hasFDerivAt
  have heq := congrArg (fun A : E →L[ℝ] ℝ => A v) (hd.unique hc)
  simpa [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left] using heq

theorem adjoint_equiv_norm_bounds [CompleteSpace E] (B : E ≃L[ℝ] E) (v : E) :
    ‖(B : E →L[ℝ] E).adjoint v‖ ≤ ‖(B : E →L[ℝ] E)‖ * ‖v‖ ∧
    ‖v‖ ≤ ‖(B.symm : E →L[ℝ] E)‖ * ‖(B : E →L[ℝ] E).adjoint v‖ := by
  constructor
  · simpa using (B : E →L[ℝ] E).adjoint.le_opNorm v
  · have hid : (B : E →L[ℝ] E).comp (B.symm : E →L[ℝ] E) =
        ContinuousLinearMap.id ℝ E := by ext x; simp
    have ha := congrArg (fun A : E →L[ℝ] E => A.adjoint) hid
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at ha
    have he : (B.symm : E →L[ℝ] E).adjoint ((B : E →L[ℝ] E).adjoint v) = v :=
      congrArg (fun A : E →L[ℝ] E => A v) ha
    have hh := (B.symm : E →L[ℝ] E).adjoint.le_opNorm ((B : E →L[ℝ] E).adjoint v)
    simpa only [he, LinearIsometryEquiv.norm_map] using hh

theorem corresponding_points_tendsto (B : E ≃L[ℝ] E) {x y : ℕ → E}
    (hxy : ∀ k, y k = B (x k)) {z : E} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto x atTop (𝓝 (B.symm z)) := by
  have he : x = B.symm ∘ y := by funext k; simp [hxy]
  rw [he]
  exact (B.symm.continuous.tendsto z).comp hy

theorem quadratic_error_transfer_nonneg (B : E ≃L[ℝ] E) {x x' z : E} {C : ℝ}
    (hC : 0 ≤ C) (h : ‖B x' - z‖ ≤ C * ‖B x - z‖ ^ 2) :
    ‖x' - B.symm z‖ ≤ ‖(B.symm : E →L[ℝ] E)‖ * C * ‖(B : E →L[ℝ] E)‖ ^ 2 *
      ‖x - B.symm z‖ ^ 2 := by
  have hsub (w : E) : B w - z = B (w - B.symm z) := by simp
  have hinv : x' - B.symm z = B.symm (B x' - z) := by simp
  have hnorm := (B : E →L[ℝ] E).le_opNorm (x - B.symm z)
  have hsquare : ‖B x - z‖^2 ≤ ‖(B : E →L[ℝ] E)‖^2 * ‖x - B.symm z‖^2 := by
    rw [hsub]
    have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow] at hp
    convert hp using 1; rfl
  calc
    _ = ‖B.symm (B x' - z)‖ := congrArg norm hinv
    _ ≤ ‖(B.symm : E →L[ℝ] E)‖ * ‖B x' - z‖ := (B.symm : E →L[ℝ] E).le_opNorm _
    _ ≤ ‖(B.symm : E →L[ℝ] E)‖ * (C * ‖B x - z‖^2) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ ‖(B.symm : E →L[ℝ] E)‖ * (C * (‖(B : E →L[ℝ] E)‖^2 * ‖x - B.symm z‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsquare hC) (norm_nonneg _)
    _ = _ := by ring

theorem quadratic_error_transfer (B : E ≃L[ℝ] E) {x x' z : E} {C : ℝ}
    (h : ‖B x' - z‖ ≤ C * ‖B x - z‖ ^ 2) :
    ‖x' - B.symm z‖ ≤ ‖(B.symm : E →L[ℝ] E)‖ * C * ‖(B : E →L[ℝ] E)‖ ^ 2 *
      ‖x - B.symm z‖ ^ 2 := by
  by_cases hC : 0 ≤ C
  · exact quadratic_error_transfer_nonneg B hC h
  have hz : ‖B x - z‖ = 0 := by
    have hsq : ‖B x - z‖^2 = 0 := by nlinarith [norm_nonneg (B x' - z), sq_nonneg ‖B x - z‖]
    nlinarith
  have hz' : ‖B x' - z‖ = 0 := by
    simp only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact le_antisymm h (norm_nonneg _)
  have hx : x = B.symm z := by
    apply B.injective
    simpa using sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hx' : x' = B.symm z := by
    apply B.injective
    simpa using sub_eq_zero.mp (norm_eq_zero.mp hz')
  simp [hx, hx']

theorem pullback_quadratic_error_transfer (B : E ≃L[ℝ] E) {x x' z : E} {C : ℝ}
    (h : ‖B x' - z‖ ≤ C * ‖B x - z‖^2) :
    ‖B (x' - B.symm z)‖ ≤ C * ‖B (x - B.symm z)‖^2 := by simpa using h

end YAND
