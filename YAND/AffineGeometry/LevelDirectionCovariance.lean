import YAND.AffineGeometry.AffineLevelTransport
import YAND.AffineGeometry.LevelNormalDirection
import YAND.AffineGeometry.GraphAffineCovariance

open Filter Module
open scoped Topology InnerProductSpace ContDiff
namespace YAND
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual C³ level-set directions transform by a positive scalar under an invertible linear map. -/
theorem analyticAffineDirection_covariant
    (hdim : finrank ℝ E = Fintype.card ι + 1)
    (B : E ≃L[ℝ] E) {f : E → ℝ} {z g q : E}
    (hf : ContDiffAt ℝ 3 f (B z))
    (hg : HasFDerivAt (f ∘ B) (innerSL ℝ g) z)
    (hq : HasFDerivAt f (innerSL ℝ q) (B z))
    (hgn : g ≠ 0) (hqn : q ≠ 0)
    (hHg : (gradientTangentHessian (f ∘ B) z g).Nondegenerate)
    (hHq : (gradientTangentHessian f (B z) q).Nondegenerate) :
    ∃ c : ℝ, 0 < c ∧
      B (analyticAffineDirection (f ∘ B) z g hdim hgn) =
        c • analyticAffineDirection f (B z) q hdim hqn := by
  have hfg : ContDiffAt ℝ 3 (f ∘ B) z := hf.comp z B.contDiff.contDiffAt
  obtain ⟨bg, hbg, ψ, hψ0, hψ, hDψ, heψ, hHψ, hdψ, _⟩ :=
    levelAffineNormalLine_graphWitness hdim hfg hg hgn hHg
  obtain ⟨bq, hbq, χ, hχ0, hχ, hDχ, heχ, hHχ, hdχ, _⟩ :=
    levelAffineNormalLine_graphWitness hdim hf hq hqn hHq
  let F := orthonormalCoordinateFrame bg
  let G := orthonormalCoordinateFrame bq
  let A := F.trans (B.trans G.symm)
  have hAB (w : (ι → ℝ) × ℝ) : G (A w) = B (F w) := by
    change G (G.symm (B (F w))) = _
    exact G.apply_symm_apply _
  have hgrad (w : E) : ⟪g, w⟫_ℝ = ⟪q, B w⟫_ℝ :=
    affineGradient_pairing B 0 (x := z) (φ := f) (g := g) (q := q)
      (by simpa only [Function.comp_def, add_zero] using hg) (by simpa only [add_zero] using hq) w
  have hnormal (w : (ι → ℝ) × ℝ) : ‖q‖ * (A w).2 = ‖g‖ * w.2 := by
    calc
      ‖q‖ * (A w).2 = ⟪q, G (A w)⟫_ℝ := (normalAligned_coordinate_inner hqn hbq (A w)).symm
      _ = ⟪q, B (F w)⟫_ℝ := congrArg (fun v => ⟪q, v⟫_ℝ) (hAB w)
      _ = ⟪g, F w⟫_ℝ := (hgrad (F w)).symm
      _ = ‖g‖ * w.2 := normalAligned_coordinate_inner hgn hbg w
  have hbottom (u : ι → ℝ) : (A (u, 0)).2 = 0 := by
    have hh := hnormal (u, 0)
    simp only [mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (norm_ne_zero_iff.mpr hqn)
  have hc : 0 < (A (0, 1)).2 := by
    have hh := hnormal (0, 1)
    simp only [mul_one] at hh
    have hp : 0 < ‖q‖ * (A (0, 1)).2 := hh ▸ norm_pos_iff.mpr hgn
    exact (mul_pos_iff_of_pos_left (norm_pos_iff.mpr hqn)).mp hp
  let Q : (ι → ℝ) → E := fun u => z + F (u, ψ u)
  have hQ0 : Q 0 = z := by simp [Q, hψ0]
  have hQcont : ContinuousAt Q 0 :=
    continuousAt_const.add (F.continuousAt.comp (continuousAt_id.prodMk hψ.continuousAt))
  have hQlim : Tendsto Q (𝓝 0) (𝓝 z) := by simpa only [hQ0] using hQcont.tendsto
  have hBQlim : Tendsto (B ∘ Q) (𝓝 0) (𝓝 (B z)) := B.continuousAt.tendsto.comp hQlim
  have hcoord (u : ι → ℝ) : G.symm (B (Q u) - B z) = A (u, ψ u) := by
    simp only [Q, map_add, add_sub_cancel_left]
    rfl
  have hOverlap : ∀ᶠ u in 𝓝 (0 : ι → ℝ),
      χ (graphChangeParameter A ψ u) = (A (u, ψ u)).2 := by
    filter_upwards [hQlim.eventually heψ, hBQlim.eventually heχ] with u hu hv
    have hlevel : (f ∘ B) (Q u) = (f ∘ B) z := hu.mpr (by
      change ψ (F.symm (Q u - z)).1 = (F.symm (Q u - z)).2
      simp [Q])
    have hh := hv.mp hlevel
    change χ (G.symm (B (Q u) - B z)).1 = (G.symm (B (Q u) - B z)).2 at hh
    rw [hcoord] at hh
    exact hh
  obtain ⟨c, hcpos, hN⟩ := graphAffineNormal_covariant_of_overlap A hψ hχ hψ0 hDψ hDχ hHψ hHχ hbottom hc hOverlap
  have hBN : B (F (graphAffineNormal ψ 0)) = c • G (graphAffineNormal χ 0) := by
    rw [← hAB, hN, map_smul]
  have hpψ := affineGraphScale_pos hHψ
  have hpχ := affineGraphScale_pos hHχ
  refine ⟨c * affineGraphScale (coordinateHessian χ 0) / affineGraphScale (coordinateHessian ψ 0),
    div_pos (mul_pos hcpos hpχ) hpψ, ?_⟩
  rw [hdψ, hdχ, map_smul]
  change (-(affineGraphScale (coordinateHessian ψ 0))⁻¹) • B (F (graphAffineNormal ψ 0)) = _
  rw [hBN, smul_smul, smul_smul]
  congr 1
  field_simp [hpψ.ne', hpχ.ne']

end YAND
