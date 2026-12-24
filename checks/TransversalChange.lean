import YAND

namespace TransversalChangeValidation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem constructedConormal {L : E →L[ℝ] F} (t : YAND.AffineTransversal L)
    (a : ℝ) (ha : a ≠ 0) (Z : E) (w : F) :
    (t.change a ha Z).conormal w = t.conormal w / a :=
  t.conormal_change (t.change a ha Z) ha Z rfl w

theorem negativeScaleReversesOrientation {L : E →L[ℝ] F} (t : YAND.AffineTransversal L) :
    (t.change (-2) (by norm_num) 0).conormal t.vector = -(1 / 2 : ℝ) := by
  rw [constructedConormal]
  norm_num

theorem genuineFundamentalScaling (X : E → F) (x : E)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (a : ℝ) (ha : a ≠ 0) (Z u v : E) :
    YAND.fundamentalFormAt (t.change a ha Z) u v = YAND.fundamentalFormAt t u v / a :=
  YAND.fundamentalFormAt_change t (t.change a ha Z) ha Z rfl u v

theorem genuineConnectionShift (X : E → F) (x : E)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (hX : ContDiffAt ℝ 2 X x)
    (V : E → E) (hV : DifferentiableAt ℝ V x) (a : ℝ) (ha : a ≠ 0) (Z u : E) :
    YAND.inducedConnectionAt (t.change a ha Z) V u = YAND.inducedConnectionAt t V u -
      (YAND.fundamentalFormAt t u (V x) / a) • Z :=
  YAND.inducedConnectionAt_change t (t.change a ha Z) hX hV ha Z rfl u

theorem genuineTransversalConnection (X : E → F) (x : E)
    (t : YAND.AffineTransversal (fderiv ℝ X x)) (hX : ContDiffAt ℝ 2 X x)
    (a : E → ℝ) (ξ : E → F) (Z : E → E)
    (ha : DifferentiableAt ℝ a x) (hξ : DifferentiableAt ℝ ξ x)
    (hZ : DifferentiableAt ℝ Z x) (hne : a x ≠ 0) (ht : t.vector = ξ x) (u : E) :
    YAND.transversalConnectionAt (t.change (a x) hne (Z x))
      (fun y => a y • ξ y + fderiv ℝ X y (Z y)) u =
      (a x * YAND.transversalConnectionAt t ξ u + fderiv ℝ a x u +
        YAND.fundamentalFormAt t u (Z x)) / a x := by
  apply YAND.transversalConnectionAt_change t _ hX ha hξ hZ hne ht
  change a x • t.vector + fderiv ℝ X x (Z x) = _
  rw [ht]

end TransversalChangeValidation

#print axioms TransversalChangeValidation.constructedConormal
#print axioms TransversalChangeValidation.negativeScaleReversesOrientation
#print axioms TransversalChangeValidation.genuineFundamentalScaling
#print axioms TransversalChangeValidation.genuineConnectionShift
#print axioms TransversalChangeValidation.genuineTransversalConnection
