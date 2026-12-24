# From the paper to Lean

The **Result** column follows the numbering of the submitted manuscript.
The [arXiv preprint](https://arxiv.org/abs/2603.28448) may use different numbers.

For the exact proposition, follow **Statement** and the target field in
[`YAND.Target`](../YAND/Statement.lean). **Proof** opens its Lean proof.
**Check** opens the independent projection of the
[complete theorem](../YAND/Main.lean#L36).

[Geometry](#geometry) · [Convergence](#convergence) · [Affine covariance](#affine-covariance) · [Appendix A](#appendix-a) · [Supporting results](#supporting-results)

## Geometry

| Result | Target field | Statement | Proof | Check |
| --- | --- | --- | --- | --- |
| Theorem 2.2 | [`theory_2_2`](../YAND/Statement.lean#L46) | [Claim](../YAND/Paper/SliceCentroidClaims.lean#L8) | [`sliceCentroid_consistency`](../YAND/Paper/SliceCentroid.lean#L72) | [Check](../checks/Complete.lean#L10) |
| Lemma 2.3 | [`theory_2_3`](../YAND/Statement.lean#L48) | [Claim](../YAND/Paper/SphereMomentClaims.lean#L9) | [`sphere_fourthMoment`](../YAND/Paper/SphereMoments.lean#L6) | [Check](../checks/Complete.lean#L15) |
| Theorem 3.1 | [`theory_3_1`](../YAND/Statement.lean#L50) | [Claim](../YAND/Paper/QuadraticClaims.lean#L9) | [`quadratic_affine_normal`](../YAND/Paper/Quadratic.lean#L6) | [Check](../checks/Complete.lean#L20) |
| Corollary 3.2 | [`theory_3_2`](../YAND/Statement.lean#L54) | [Claim](../YAND/Paper/QuadraticClaims.lean#L22) | [`quadratic_exact_step`](../YAND/Paper/Quadratic.lean#L19) | [Check](../checks/Complete.lean#L27) |
| Theorem 4.1 | [`theory_4_1`](../YAND/Statement.lean#L58) | [Claim](../YAND/Paper/DescentClaims.lean#L8) | [`affine_normal_descent`](../YAND/Paper/DescentTheorems.lean#L6) | [Check](../checks/Complete.lean#L34) |

## Convergence

| Result | Target field | Statement | Proof | Check |
| --- | --- | --- | --- | --- |
| Lemma 7.3 | [`theory_7_3`](../YAND/Statement.lean#L62) | [Claim](../YAND/Paper/WolfeClaims.lean#L15) | [`angle_bound`](../YAND/Paper/Wolfe.lean#L8) | [Check](../checks/Complete.lean#L41) |
| Lemma 7.4 | [`theory_7_4`](../YAND/Statement.lean#L65) | [Claim](../YAND/Paper/Claims.lean#L16) | [`armijo_lemma`](../YAND/Paper/Armijo.lean#L9) | [Check](../checks/Complete.lean#L47) |
| Theorem 7.5 | [`theory_7_5`](../YAND/Statement.lean#L68) | [Claim](../YAND/Paper/GlobalClaims.lean#L17) | [`armijo_global`](../YAND/Paper/GlobalArmijo.lean#L6) | [Check](../checks/Complete.lean#L53) |
| Theorem 7.6 | [`theory_7_6`](../YAND/Statement.lean#L71) | [Claim](../YAND/Paper/StrongClaims.lean#L12) | [`armijo_strong_convex`](../YAND/Paper/StrongConvex.lean#L8) | [Check](../checks/Complete.lean#L59) |
| Corollary 7.8 | [`theory_7_8`](../YAND/Statement.lean#L74) | [Claim](../YAND/Paper/GlobalClaims.lean#L46) | [`armijo_pl_rate`](../YAND/Paper/PL.lean#L6) | [Check](../checks/Complete.lean#L65) |
| Theorem 7.9 | [`theory_7_9`](../YAND/Statement.lean#L77) | [Claim](../YAND/Paper/WolfeClaims.lean#L25) | [`strongWolfe_global`](../YAND/Paper/Wolfe.lean#L15) | [Check](../checks/Complete.lean#L71) |
| Lemma 7.11 | [`theory_7_11`](../YAND/Statement.lean#L80) | [Claim](../YAND/Paper/ExactClaims.lean#L8) | [`exact_decrease`](../YAND/Paper/ExactSearch.lean#L7) | [Check](../checks/Complete.lean#L77) |
| Theorem 7.12 | [`theory_7_12`](../YAND/Statement.lean#L83) | [Claim](../YAND/Paper/ExactClaims.lean#L15) | [`exact_pl_rate`](../YAND/Paper/ExactSearch.lean#L16) | [Check](../checks/Complete.lean#L83) |
| Theorem 7.13 | [`theory_7_13`](../YAND/Statement.lean#L86) | [Claim](../YAND/Paper/ExactClaims.lean#L32) | [`exact_comparison`](../YAND/Paper/ExactSearch.lean#L35) | [Check](../checks/Complete.lean#L89) |
| Lemma 7.15 | [`theory_7_15`](../YAND/Statement.lean#L89) | [Claim](../YAND/Paper/LocalNewtonClaims.lean#L10) | [`scaled_newton_coincidence`](../YAND/Paper/LocalNewton.lean#L7) | [Check](../checks/Complete.lean#L95) |
| Theorem 7.16 | [`theory_7_16`](../YAND/Statement.lean#L93) | [Claim](../YAND/Paper/LocalIterationClaims.lean#L9) | [`local_quadratic_iteration`](../YAND/Paper/LocalIteration.lean#L6) | [Check](../checks/Complete.lean#L102) |
| Theorem 7.19 | [`theory_7_19`](../YAND/Statement.lean#L97) | [Claim](../YAND/Paper/HybridClaims.lean#L12) | [`hybrid_armijo`](../YAND/Paper/Hybrid.lean#L10) | [Check](../checks/Complete.lean#L109) |

## Affine covariance

| Result | Target field | Statement | Proof | Check |
| --- | --- | --- | --- | --- |
| Lemma 9.1 | [`theory_9_1`](../YAND/Statement.lean#L101) | [Claim](../YAND/Paper/GeometricCorrespondencesClaim.lean#L10) | [`geometric_correspondences`](../YAND/Paper/GeometricCorrespondences.lean#L8) | [Check](../checks/Complete.lean#L116) |
| Lemma 9.2 | [`theory_9_2`](../YAND/Statement.lean#L104) | [Claim](../YAND/Paper/DirectionCovarianceClaims.lean#L11) | [`direction_covariance`](../YAND/Paper/DirectionCovariance.lean#L7) | [Check](../checks/Complete.lean#L122) |
| Corollary 9.4 | [`theory_9_4`](../YAND/Statement.lean#L108) | [Claim](../YAND/Paper/DirectionCovarianceClaims.lean#L26) | [`isotropic_direction`](../YAND/Paper/DirectionCovariance.lean#L13) | [Check](../checks/Complete.lean#L129) |
| Lemma 9.5 | [`theory_9_5`](../YAND/Statement.lean#L112) | [Inline](../YAND/Statement.lean#L112) | [`exact_rescaling`](../YAND/Paper/Rescaling.lean#L8) | [Check](../checks/Complete.lean#L136) |
| Theorem 9.6 | [`theory_9_6`](../YAND/Statement.lean#L119) | [Claim](../YAND/Paper/ScalarRunClaims.lean#L10) | [`affine_exactRun`](../YAND/Paper/ScalarRuns.lean#L6) | [Check](../checks/Complete.lean#L146) |
| Theorem 9.8 | [`theory_9_8`](../YAND/Statement.lean#L123) | [Claim](../YAND/Paper/AffineSearchClaims.lean#L12) | [`affine_armijo`](../YAND/Paper/AffineSearch.lean#L9) | [Check](../checks/Complete.lean#L153) |
| Theorem 9.9 | [`theory_9_9`](../YAND/Statement.lean#L127) | [Claim](../YAND/Paper/AffineSearchClaims.lean#L37) | [`affine_strongWolfe`](../YAND/Paper/AffineSearch.lean#L22) | [Check](../checks/Complete.lean#L160) |
| Theorem 9.11 | [`theory_9_11`](../YAND/Statement.lean#L131) | [Claim](../YAND/Paper/ScalarRunClaims.lean#L29) | [`scalarProcedure_covariance`](../YAND/Paper/ScalarRuns.lean#L13) | [Check](../checks/Complete.lean#L167) |
| Corollary 9.13 | [`theory_9_13`](../YAND/Statement.lean#L135) | [Claim](../YAND/Paper/CoordinateClaims.lean#L12) | [`coordinate_rate_transfer`](../YAND/Paper/Coordinates.lean#L10) | [Check](../checks/Complete.lean#L174) |
| Corollary 9.14 | [`theory_9_14`](../YAND/Statement.lean#L138) | [Claim](../YAND/Paper/TransferClaims.lean#L10) | [`function_complexity_transfer`](../YAND/Paper/Transfer.lean#L7) | [Check](../checks/Complete.lean#L180) |

## Appendix A

| Result | Target field | Statement | Proof | Check |
| --- | --- | --- | --- | --- |
| Theorem A.5 | [`theory_A_5`](../YAND/Statement.lean#L141) | [Claim](../YAND/Paper/GaussClaims.lean#L11) | [`gauss`](../YAND/Paper/Gauss.lean#L15) | [Check](../checks/Complete.lean#L186) |
| Theorem A.6 | [`theory_A_6`](../YAND/Statement.lean#L147) | [Claim](../YAND/Paper/WeingartenClaims.lean#L10) | [`weingarten`](../YAND/Paper/Weingarten.lean#L12) | [Check](../checks/Complete.lean#L195) |
| Theorem A.10 | [`theory_A_10`](../YAND/Statement.lean#L153) | [Claim](../YAND/Paper/GeometryClaims.lean#L24) | [`affine_normal_exists`](../YAND/Paper/GeometryTheorems.lean#L12) | [Check](../checks/Complete.lean#L204) |
| Theorem A.11 | [`theory_A_11`](../YAND/Statement.lean#L158) | [Claim](../YAND/Paper/GeometryClaims.lean#L44) | [`affine_data_covariance`](../YAND/Paper/GeometryTheorems.lean#L31) | [Check](../checks/Complete.lean#L212) |
| Theorem A.12 | [`theory_A_12`](../YAND/Statement.lean#L163) | [Claim](../YAND/Paper/EuclideanNormalClaims.lean#L13) | [`euclidean_normal`](../YAND/Paper/EuclideanNormal.lean#L10) | [Check](../checks/Complete.lean#L220) |

## Supporting results

| Result | Target field | Statement | Proof | Check |
| --- | --- | --- | --- | --- |
| Gradient bounds on a sublevel set | [`gradientBounds`](../YAND/Statement.lean#L167) | [Claim](../YAND/Paper/Claims.lean#L32) | [`gradient_bounds`](../YAND/Paper/GradientBounds.lean#L9) | [Check](../checks/Complete.lean#L227) |
| Existence of an Armijo run | [`armijoRunExists`](../YAND/Statement.lean#L170) | [Claim](../YAND/Paper/GlobalClaims.lean#L33) | [`armijo_run_exists`](../YAND/Paper/GlobalArmijo.lean#L18) | [Check](../checks/Complete.lean#L233) |
| Existence of a strong Wolfe run | [`wolfeRunExists`](../YAND/Statement.lean#L173) | [Claim](../YAND/Paper/WolfeClaims.lean#L47) | [`strongWolfe_run_exists`](../YAND/Paper/Wolfe.lean#L35) | [Check](../checks/Complete.lean#L239) |
| Analytic bound on the tangential component | [`tangentBound`](../YAND/Statement.lean#L176) | [Claim](../YAND/Paper/TangentBoundClaims.lean#L10) | [`analytic_tangent_bound`](../YAND/Paper/TangentBound.lean#L9) | [Check](../checks/Complete.lean#L245) |
| Local acceptance of a full Armijo step | [`localArmijo`](../YAND/Statement.lean#L180) | [Claim](../YAND/Paper/LocalSearchClaims.lean#L9) | [`local_unit_armijo`](../YAND/Paper/LocalSearch.lean#L6) | [Check](../checks/Complete.lean#L252) |
| Local acceptance of a full strong Wolfe step | [`localWolfe`](../YAND/Statement.lean#L184) | [Claim](../YAND/Paper/LocalSearchClaims.lean#L17) | [`local_unit_strongWolfe`](../YAND/Paper/LocalSearch.lean#L12) | [Check](../checks/Complete.lean#L259) |

## Reading Lemma 9.5

The field `theory_9_5` states the equivalence for individual positive step lengths
and equality of the resulting points. The companion theorem
[`exact_rescaling_argmin`](../YAND/Paper/Rescaling.lean#L18) gives the equality of the full sets of minimizers.
Its [independent check](../checks/Exact.lean#L89) includes cases with no minimizer and with ties.
This companion theorem belongs to the same paper result.

The [machine-readable index](../verification/target-map.json) includes the full field types,
result titles and source locations. See [verification and scope](VERIFICATION.md) for the hypotheses.
