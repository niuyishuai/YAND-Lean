import YAND.AffineGeometry.ParametricGerm
import YAND.AffineGeometry.GraphTransversal
import YAND.AffineGeometry.GraphVolume
import YAND.AffineGeometry.OrthonormalFrame

open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace YAND
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def graphCoordinateEmbedding : ((ι → ℝ) × ℝ) ≃L[ℝ] ((ι ⊕ Unit) → ℝ) :=
  (((LinearEquiv.refl ℝ (ι → ℝ)).prodCongr (LinearEquiv.funUnique Unit ℝ ℝ).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow ι Unit ℝ ℝ).symm).toContinuousLinearEquiv

omit [DecidableEq ι] in
@[simp] theorem graphCoordinateEmbedding_apply (w : (ι → ℝ) × ℝ) :
    graphCoordinateEmbedding w = Sum.elim w.1 (fun _ : Unit => w.2) := rfl

noncomputable def coordinateGraph (ψ : (ι → ℝ) → ℝ) (u : ι → ℝ) : (ι ⊕ Unit) → ℝ :=
  graphCoordinateEmbedding (u, ψ u)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem coordinateGraph_contDiffAt {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ} {n : WithTop ℕ∞}
    (hψ : ContDiffAt ℝ n ψ x) : ContDiffAt ℝ n (coordinateGraph ψ) x := by
  unfold coordinateGraph
  exact
    (graphCoordinateEmbedding (ι := ι)).contDiff.contDiffAt.comp x (contDiffAt_id.prodMk hψ)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem coordinateGraph_fderiv {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (coordinateGraph ψ) x =
      graphCoordinateEmbedding.toContinuousLinearMap.comp (graphTangent (fderiv ℝ ψ x)) := by
  unfold coordinateGraph
  exact
    ((graphCoordinateEmbedding (ι := ι)).hasFDerivAt.comp x (hasFDerivAt_graph hψ.hasFDerivAt)).fderiv

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq ι] in
theorem coordinateGraph_secondFDeriv {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (coordinateGraph ψ)) x u v =
      graphCoordinateEmbedding (0, fderiv ℝ (fderiv ℝ ψ) x u v) := by
  have hp : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hX : DifferentiableAt ℝ (fderiv ℝ (coordinateGraph ψ)) x :=
    ((coordinateGraph_contDiffAt hψ).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun y => fderiv ℝ (coordinateGraph ψ) y v) =ᶠ[𝓝 x]
      graphCoordinateEmbedding ∘ (fun y => graphTangent (fderiv ℝ ψ y) v) := by
    filter_upwards [hψ.eventually (by norm_num)] with y hy
    rw [coordinateGraph_fderiv (hy.differentiableAt (by norm_num))]
    rfl
  have hd := congrArg (fun L : (ι → ℝ) →L[ℝ] ((ι ⊕ Unit) → ℝ) => L u) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply hX (differentiableAt_const v), (graphCoordinateEmbedding (ι := ι)).comp_fderiv] at hd
  rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hd
  change fderiv ℝ (fderiv ℝ (coordinateGraph ψ)) x u v =
    graphCoordinateEmbedding (fderiv ℝ (fun y => graphTangent (fderiv ℝ ψ y) v) x u) at hd
  rw [fderiv_graphTangent_field hp] at hd
  exact hd

noncomputable def coordinateGraphTransversal {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) : AffineTransversal (fderiv ℝ (coordinateGraph ψ) x) :=
  ((graphAffineTransversal (fderiv ℝ ψ x) (0, 1) (by simp)).mapLinearEquiv graphCoordinateEmbedding).congrLinear
    (coordinateGraph_fderiv hψ).symm

omit [DecidableEq ι] in
theorem coordinateGraphTransversal_conormal {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (w : (ι → ℝ) × ℝ) :
    (coordinateGraphTransversal hψ).conormal (graphCoordinateEmbedding w) =
      graphConormal (fderiv ℝ ψ x) w := by
  have hh := (graphAffineTransversal (fderiv ℝ ψ x) (0, 1) (by simp)).conormal_linearImage
    (coordinateGraphTransversal hψ) graphCoordinateEmbedding (coordinateGraph_fderiv hψ) rfl w
  rw [hh, graphAffineTransversal_conormal]
  simp

theorem coordinateGraph_frame {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) (w : (ι → ℝ) × ℝ) :
    transversalFrameMatrix (fderiv ℝ (coordinateGraph ψ) x) (graphCoordinateEmbedding w) =
      graphFrameMatrix (fderiv ℝ ψ x) w := by
  ext i j
  cases j with
  | inl j =>
    rw [graphFrameMatrix_tangentColumn]
    change (fderiv ℝ (coordinateGraph ψ) x (Pi.single j 1)) i = _
    rw [coordinateGraph_fderiv hψ]
    rfl
  | inr j =>
    cases j
    rw [graphFrameMatrix_transversalColumn]
    rfl

theorem coordinateGraphTransversal_det {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    (transversalFrameMatrix (fderiv ℝ (coordinateGraph ψ) x) (coordinateGraphTransversal hψ).vector).det = 1 := by
  change (transversalFrameMatrix (fderiv ℝ (coordinateGraph ψ) x) (graphCoordinateEmbedding (0, 1))).det = 1
  rw [coordinateGraph_frame hψ, graphFrameMatrix_det]
  simp

theorem coordinateGraph_fundamental {ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    parametricFundamentalMatrix (coordinateGraphTransversal (hψ.differentiableAt (by norm_num))) =
      coordinateHessian ψ x := by
  ext i j
  change (coordinateGraphTransversal _).conormal
    (fderiv ℝ (fderiv ℝ (coordinateGraph ψ)) x (Pi.single i 1) (Pi.single j 1)) = _
  rw [coordinateGraph_secondFDeriv hψ, coordinateGraphTransversal_conormal]
  simp only [graphConormal_apply, map_zero, sub_zero, coordinateHessian]

end YAND
