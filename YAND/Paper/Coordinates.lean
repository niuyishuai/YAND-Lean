import YAND.Paper.CoordinateClaims
import YAND.AffineGeometry.Coordinates

open Filter
open scoped Topology
namespace YAND.Paper
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem coordinate_rate_transfer : CoordinateRateTransferClaim E := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro B φ f q g x y he hf hφ _hb hxy
  have hi : sInf (Set.range f) = sInf (Set.range φ) := by
    rw [he]
    exact infimum_comp_equiv B.toEquiv φ
  have hgap (k : ℕ) : f (x k) - sInf (Set.range f) = φ (y k) - sInf (Set.range φ) :=
    corresponding_function_gaps B.toEquiv φ he hxy k
  have hgrad (k : ℕ) : g (x k) = (B : E →L[ℝ] E).adjoint (q (y k)) := by
    rw [hxy]
    exact gradient_comp_equiv B hf hφ he (x k)
  have hInv : 0 < ‖(B.symm : E →L[ℝ] E)‖ := by
    have h := leastSingularValue_pos B
    rw [leastSingularValue_eq_inv_norm] at h
    exact one_div_pos.mp h
  have hbounds (k : ℕ) : leastSingularValue B * ‖q (y k)‖ ≤ ‖g (x k)‖ ∧
      ‖g (x k)‖ ≤ ‖(B : E →L[ℝ] E)‖ * ‖q (y k)‖ := by
    rw [hgrad]
    obtain ⟨hu, hl⟩ := adjoint_equiv_norm_bounds B (q (y k))
    refine ⟨?_, hu⟩
    rw [leastSingularValue_eq_inv_norm]
    have hh : ‖q (y k)‖ / ‖(B.symm : E →L[ℝ] E)‖ ≤
        ‖(B : E →L[ℝ] E).adjoint (q (y k))‖ :=
      (div_le_iff₀ hInv).mpr (by simpa only [mul_comm] using hl)
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  refine ⟨hi, hgap, ?_, ?_, ?_, ?_, hbounds, ?_, ?_⟩
  · intro a ha k
    exact (hgap k).trans_le (ha k)
  · intro z hz
    exact corresponding_points_tendsto B hxy hz
  · intro z C k hk
    apply quadratic_error_transfer B
    simpa only [hxy] using hk
  · intro z C k hk
    apply pullback_quadratic_error_transfer B
    simpa only [hxy] using hk
  · intro hq
    apply squeeze_zero (fun k => norm_nonneg (g (x k))) (fun k => (hbounds k).2)
    simpa only [mul_zero] using tendsto_const_nhds.mul hq
  · intro z w r
    simp

end YAND.Paper
