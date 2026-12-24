# Third-party sources and attribution

## Mathlib

[Mathlib](https://github.com/leanprover-community/mathlib4) is the only direct
external Lake dependency. The [package list](docs/DEPENDENCIES.md) records
the pinned commits of all nine external packages. Lake obtains the packages
separately. Each retains its own license and notices.

## DifferentialGeometry

The following files include adaptations from
[qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry/tree/788efe97894474c032de6dfb1289d515f613d15a)
at commit `788efe97894474c032de6dfb1289d515f613d15a`.
They use the local YAND namespace and Lean/Mathlib 4.34.1.

| Local module | Adaptation |
| --- | --- |
| [Jacobi](YAND/AffineGeometry/Jacobi.lean) | Eight declarations for the determinant derivative and its regularity, with reduced imports |
| [ChartPullback](YAND/AffineGeometry/ChartPullback.lean) | Chart pullbacks and the commutator for ambient vector-valued maps |
| [MonotoneGraph](YAND/Analysis/MonotoneGraph.lean) | Implicit graphs under a strict derivative sign condition |
| [ParametricIntervalIntegral](YAND/Analysis/ParametricIntervalIntegral.lean) | Differentiation of parameter-dependent interval integrals |

The determinant results come from `Analysis/Integration/Measure/Jacobian/Derivative.lean`
and `Analysis/Calculus/Matrix/Determinant.lean`. The chart argument follows
`DifferentialGeometry.Geometry.Connection.ChartFrame.ChartLieBracket`.
The two analysis modules adapt
`Analysis/Calculus/Inverse/MonotoneGraph.lean` and
`Analysis/Calculus/Derivative/ParametricIntervalIntegral.lean`.
The source headers describe the local adaptations.

Copyright 2026 The DifferentialGeometry contributors.  
[Apache License 2.0](LICENSES/DifferentialGeometry-Apache-2.0.txt) ·
[Applicable notice](LICENSES/DifferentialGeometry-NOTICE.txt)

The [full upstream NOTICE](https://github.com/qinz1yang/differential-geometry/blob/788efe97894474c032de6dfb1289d515f613d15a/NOTICE)
also covers components that are absent from these four adaptations.
No separate DifferentialGeometry installation is required.

## Verification

The [workflow](.github/workflows/lean.yml) pins its external actions by commit.
