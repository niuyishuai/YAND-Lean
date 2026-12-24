import YAND

open Module
open scoped InnerProductSpace ContDiff
namespace NormalCoordinatesValidation
open YAND

theorem gradientThreeFour :
    ∃ C : ((Fin 1 → ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      C (0, 1) = (5 : ℝ)⁻¹ • !₂[3, 4] ∧
      ∀ w, ⟪(!₂[3, 4] : EuclideanSpace ℝ (Fin 2)), C w⟫_ℝ = 5 * w.2 := by
  have hg : (!₂[3, 4] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have hh := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num at hh
  have hn : ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_succ]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  obtain ⟨b, hb⟩ := exists_normalAligned_orthonormalBasis
    (ι := Fin 1) (by simp : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 1) + 1) hg
  refine ⟨orthonormalCoordinateFrame b, ?_, ?_⟩
  · simpa [hn, orthonormalCoordinateFrame_normal] using hb
  · intro w
    simpa [hn] using normalAligned_coordinate_inner hg hb w

theorem tangentNondegeneracy
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : OrthonormalBasis (ι ⊕ Unit) ℝ E} {f : E → ℝ} {z g : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : g ≠ 0) (hb : b (Sum.inr ()) = ‖g‖⁻¹ • g) :
    (gradientTangentHessian f z g).Nondegenerate ↔
      IsUnit (levelTangentHessian (normalCoordinateFunction b f z) 0).det :=
  normalCoordinateFunction_tangent_nondegenerate hf hg hb

theorem ambientGraphAndDescent
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = Fintype.card ι + 1) {f : E → ℝ} {z g : E}
    (hf : ContDiffAt ℝ 3 f z) (hgrad : HasFDerivAt f (innerSL ℝ g) z) (hg : g ≠ 0)
    (hH : (gradientTangentHessian f z g).Nondegenerate) :
    ∃ b : OrthonormalBasis (ι ⊕ Unit) ℝ E,
      b (Sum.inr ()) = ‖g‖⁻¹ • g ∧
      ∃ ψ : (ι → ℝ) → ℝ, ContDiffAt ℝ 3 ψ 0 ∧ IsUnit (coordinateHessian ψ 0).det ∧
        (- (affineGraphScale (coordinateHessian ψ 0))⁻¹) • graphAffineNormal ψ 0 =
          levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖ ∧
        ⟪g, orthonormalCoordinateFrame b
          (levelAffineDirection (normalCoordinateFunction b f z) 0 ‖g‖)⟫_ℝ = -‖g‖ := by
  obtain ⟨b, hb, ψ, _, hψ, _, _, hA, hn, hd⟩ := exists_normalAligned_levelGraph hdim hf hgrad hg hH
  exact ⟨b, hb, ψ, hψ, hA, hn, hd⟩

#print axioms gradientThreeFour
#print axioms tangentNondegeneracy
#print axioms ambientGraphAndDescent
end NormalCoordinatesValidation
