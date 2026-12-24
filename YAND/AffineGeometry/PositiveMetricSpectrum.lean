import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Module

open Matrix
open scoped InnerProductSpace
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
/-- The shape endomorphism associated with a positive first and second fundamental form has
an orthonormal eigenbasis for the actual first-form metric. No Euclidean coordinate assumption. -/
theorem positive_generalized_spectral_basis {G H : Matrix ι ι ℝ}
    (hG : G.PosDef) (hH : H.PosDef) :
    ∃ b : Basis (Fin (Fintype.card ι)) ℝ (ι → ℝ),
    ∃ k : Fin (Fintype.card ι) → ℝ,
      (∀ i, 0 < k i) ∧
      (∀ i, (G⁻¹ * H) *ᵥ b i = k i • b i) ∧
      (∀ i j, b i ⬝ᵥ (G *ᵥ b j) = if i = j then 1 else 0) ∧
      (G⁻¹ * H).det = ∏ i, k i := by
  let nG : NormedAddCommGroup (ι → ℝ) := G.toNormedAddCommGroup hG
  let : SeminormedAddCommGroup (ι → ℝ) := nG.toSeminormedAddCommGroup
  let iG : InnerProductSpace ℝ (ι → ℝ) := G.toInnerProductSpace hG.posSemidef
  let : NormedSpace ℝ (ι → ℝ) := iG.toNormedSpace
  let S : Module.End ℝ (ι → ℝ) := Matrix.toLin' (G⁻¹ * H)
  have hinn (u v : ι → ℝ) : ⟪u, v⟫_ℝ = u ⬝ᵥ (G *ᵥ v) := by
    change (G *ᵥ v) ⬝ᵥ star u = _
    simp only [star_trivial, dotProduct_comm]
  have hGS (v : ι → ℝ) : G *ᵥ S v = H *ᵥ v := by
    change G *ᵥ ((G⁻¹ * H) *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.one_mul]
  have hGs (u v : ι → ℝ) : u ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ u) := by
    simpa only [star_trivial] using hG.isHermitian.star_dotProduct_mulVec_comm u v
  have hHs (u v : ι → ℝ) : u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
    simpa only [star_trivial] using hH.isHermitian.star_dotProduct_mulVec_comm u v
  have hS : S.IsSymmetric := by
    intro u v
    rw [hinn, hinn, hGs, hGS, hGS, hHs]
  have hd : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := by simp
  let b := hS.eigenvectorBasis hd
  let k := hS.eigenvalues hd
  have hEigen (i : Fin (Fintype.card ι)) : S (b i) = k i • b i :=
    hS.apply_eigenvectorBasis hd i
  have hPos (i : Fin (Fintype.card ι)) : 0 < k i := by
    have hh := hH.dotProduct_mulVec_pos (b.toBasis.ne_zero i)
    simp only [star_trivial] at hh
    change 0 < b i ⬝ᵥ (H *ᵥ b i) at hh
    rw [← hGS, hEigen, Matrix.mulVec_smul, dotProduct_smul] at hh
    have hn : b i ⬝ᵥ (G *ᵥ b i) = 1 := by rw [← hinn]; exact b.inner_eq_one i
    simpa only [smul_eq_mul, hn, mul_one] using hh
  refine ⟨b.toBasis, k, hPos, hEigen, ?_, ?_⟩
  · intro i j
    rw [← hinn]
    exact b.inner_eq_ite i j
  · have hh := hS.det_eq_prod_eigenvalues hd
    simpa only [S, LinearMap.det_toLin', RCLike.ofReal_real_eq_id, id_eq, k] using hh

end YAND
