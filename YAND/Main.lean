import YAND.Paper.GeometricCorrespondences
import YAND.Statement
import YAND.Paper.SliceCentroid
import YAND.Paper.SphereMoments
import YAND.Paper.Quadratic
import YAND.Paper.DescentTheorems
import YAND.Paper.Wolfe
import YAND.Paper.Armijo
import YAND.Paper.GlobalArmijo
import YAND.Paper.StrongConvex
import YAND.Paper.PL
import YAND.Paper.ExactSearch
import YAND.Paper.LocalNewton
import YAND.Paper.LocalIteration
import YAND.Paper.Hybrid
import YAND.Paper.DirectionCovariance
import YAND.Paper.Rescaling
import YAND.Paper.ScalarRuns
import YAND.Paper.AffineSearch
import YAND.Paper.Coordinates
import YAND.Paper.Transfer
import YAND.Paper.Gauss
import YAND.Paper.Weingarten
import YAND.Paper.GeometryTheorems
import YAND.Paper.EuclideanNormal
import YAND.Paper.GradientBounds
import YAND.Paper.TangentBound
import YAND.Paper.LocalSearch
open scoped Manifold ContDiff
section
universe uI uE uF uM uS
namespace YAND
open Paper

/-- Complete proof of the fixed, independently stated manuscript target. -/
theorem main_theorem : Target.{uI, uE, uF, uM, uS} where
  theory_2_2 := by
    exact sliceCentroid_consistency
  theory_2_3 := by
    exact sphere_fourthMoment
  theory_3_1 := by
    intro ι E _ _ _ _ _
    exact quadratic_affine_normal ι E
  theory_3_2 := by
    intro ι E _ _ _ _ _
    exact quadratic_exact_step ι E
  theory_4_1 := by
    intro ι E _ _ _ _ _
    exact affine_normal_descent ι E
  theory_7_3 := by
    intro E _ _
    exact angle_bound E
  theory_7_4 := by
    intro E _ _
    exact armijo_lemma E
  theory_7_5 := by
    intro E _ _ _
    exact armijo_global E
  theory_7_6 := by
    intro E _ _ _
    exact armijo_strong_convex E
  theory_7_8 := by
    intro E _ _
    exact armijo_pl_rate E
  theory_7_9 := by
    intro E _ _
    exact strongWolfe_global E
  theory_7_11 := by
    intro E _ _
    exact exact_decrease E
  theory_7_12 := by
    intro E _ _
    exact exact_pl_rate E
  theory_7_13 := by
    intro E _ _
    exact exact_comparison E
  theory_7_15 := by
    intro ι E _ _ _ _ _
    exact scaled_newton_coincidence ι E
  theory_7_16 := by
    intro ι E _ _ _ _ _
    exact local_quadratic_iteration ι E
  theory_7_19 := by
    intro ι E _ _ _ _ _
    exact hybrid_armijo ι E
  theory_9_1 := by
    intro E _ _ _ _ _
    exact geometric_correspondences E
  theory_9_2 := by
    intro ι E _ _ _ _ _
    exact direction_covariance ι E
  theory_9_4 := by
    intro ι E _ _ _ _ _
    exact isotropic_direction ι E
  theory_9_5 := by
    intro E _ _ f x d a scale hd hs
    exact exact_rescaling f x d a scale hd hs
  theory_9_6 := by
    intro ι E _ _ _ _ _
    exact affine_exactRun ι E
  theory_9_8 := by
    intro ι E _ _ _ _ _
    exact affine_armijo ι E
  theory_9_9 := by
    intro ι E _ _ _ _ _
    exact affine_strongWolfe ι E
  theory_9_11 := by
    intro ι E _ _ _ _ _ S
    exact scalarProcedure_covariance ι E S
  theory_9_13 := by
    intro E _ _ _ _
    exact coordinate_rate_transfer E
  theory_9_14 := by
    intro E _ _
    exact function_complexity_transfer E
  theory_A_5 := by
    intro E F M _ _ _ _ _ _ _ _ _
    exact gauss E F M
  theory_A_6 := by
    intro E F M _ _ _ _ _ _ _ _ _
    exact weingarten E F M
  theory_A_10 := by
    intro ι _ _ _ M _ _ _
    exact affine_normal_exists
  theory_A_11 := by
    intro ι _ _ _ M _ _ _
    exact affine_data_covariance
  theory_A_12 := by
    intro ι M _ _ _ _ _
    exact euclidean_normal ι M
  gradientBounds := by
    intro E _ _
    exact gradient_bounds E
  armijoRunExists := by
    intro E _ _
    exact armijo_run_exists E
  wolfeRunExists := by
    intro E _ _
    exact strongWolfe_run_exists E
  tangentBound := by
    intro ι E _ _ _ _ _
    exact analytic_tangent_bound ι E
  localArmijo := by
    intro ι E _ _ _ _ _
    exact local_unit_armijo ι E
  localWolfe := by
    intro ι E _ _ _ _ _
    exact local_unit_strongWolfe ι E

end YAND
end
