import YAND.AffineGeometry.TransversalFrame
import YAND.AffineGeometry.GraphFrame

namespace YAND
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph decomposition as an instance of the general transversal frame. -/
def graphAffineTransversal (p : E →L[ℝ] ℝ) (ξ : E × ℝ) (hξ : graphConormal p ξ ≠ 0) :
    AffineTransversal (graphTangent p) where
  vector := ξ
  bijective := (Function.bijective_iff_existsUnique _).2 (graph_transversal_unique p hξ)

variable [CompleteSpace E]

theorem graphAffineTransversal_conormal (p : E →L[ℝ] ℝ) (ξ w : E × ℝ)
    (hξ : graphConormal p ξ ≠ 0) :
    (graphAffineTransversal p ξ hξ).conormal w = graphConormal p w / graphConormal p ξ :=
  graph_transversal_coefficient p hξ ((graphAffineTransversal p ξ hξ).decomposition w)

theorem graphAffineTransversal_tangentProjection (p : E →L[ℝ] ℝ) (ξ w : E × ℝ)
    (hξ : graphConormal p ξ ≠ 0) :
    (graphAffineTransversal p ξ hξ).tangentProjection w =
      w.1 - (graphConormal p w / graphConormal p ξ) • ξ.1 := by
  have h := congrArg Prod.fst ((graphAffineTransversal p ξ hξ).decomposition w)
  change (graphAffineTransversal p ξ hξ).tangentProjection w +
    (graphAffineTransversal p ξ hξ).conormal w • ξ.1 = w.1 at h
  rw [graphAffineTransversal_conormal] at h
  exact eq_sub_iff_add_eq.mpr h

end YAND
