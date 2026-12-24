# YAND-Lean v1.0.0

Lean 4 proofs for *Yau's Affine Normal Descent: Algorithmic Framework and Convergence Analysis*  
**Yi-Shuai Niu, Artan Sheshmani and Shing-Tung Yau**

[Preprint on arXiv](https://arxiv.org/abs/2603.28448) · [Theorem index](docs/THEOREM_MAP.md) · [Verification](docs/VERIFICATION.md) · [Dependencies](docs/DEPENDENCIES.md) · [BibTeX](CITATION.bib) · [Software citation](CITATION.cff)

Yau's Affine Normal Descent (YAND) uses the affine normals of level sets to
choose search directions in smooth optimization. This library formalizes the
geometry, descent criteria, line searches, convergence rates and affine covariance
of the method.

The [statement of `YAND.Target`](YAND/Statement.lean) collects **32 numbered results**
and **six supporting results**. The theorem
[`YAND.main_theorem`](YAND/Main.lean#L36) proves all 38 fields.
The [independent check](checks/Complete.lean) restates each field with its hypotheses.

## Find a proof

| Identifier | Result | Lean |
| --- | --- | --- |
| Theorem 2.2 | Limit of the slice-centroid direction | [Statement](YAND/Paper/SliceCentroidClaims.lean#L8) · [Proof](YAND/Paper/SliceCentroid.lean#L72) · [Check](checks/Complete.lean#L10) |
| Theorem 3.1 | The Newton ray on strictly convex quadratics | [Statement](YAND/Paper/QuadraticClaims.lean#L9) · [Proof](YAND/Paper/Quadratic.lean#L6) · [Check](checks/Complete.lean#L20) |
| Theorem 7.5 | Global convergence with Armijo backtracking | [Statement](YAND/Paper/GlobalClaims.lean#L17) · [Proof](YAND/Paper/GlobalArmijo.lean#L6) · [Check](checks/Complete.lean#L53) |
| Theorem 7.16 | Quadratic convergence with local scaling | [Statement](YAND/Paper/LocalIterationClaims.lean#L9) · [Proof](YAND/Paper/LocalIteration.lean#L6) · [Check](checks/Complete.lean#L102) |
| Theorem 9.11 | Affine covariance of a scalar line search | [Statement](YAND/Paper/ScalarRunClaims.lean#L29) · [Proof](YAND/Paper/ScalarRuns.lean#L13) · [Check](checks/Complete.lean#L167) |

The [complete index](docs/THEOREM_MAP.md) follows the theorem numbering of the
submitted manuscript and links each result to its statement, proof and check.
The Lean statements specify the precise hypotheses and use exact arithmetic.
Numerical experiments and floating-point implementations lie outside the proof scope.

## Build and verify

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later.
Open a terminal at the root of the extracted archive or Git checkout, next to
`lakefile.toml`. The first two commands require internet access.

```sh
elan toolchain install leanprover/lean4:v4.34.1
lake exe cache get
python3 scripts/verify.py --jobs 2
```

Lake fetches Mathlib and its eight transitive dependencies at the commits in
[`lake-manifest.json`](lake-manifest.json). The last command builds the library,
runs all 62 check files and audits the transitive axioms of every production
declaration. It saves logs and a JSON report under `.verification/`.

For a shorter check after setup, run `python3 scripts/verify.py --quick`.
For a build alone, run `lake build`. See [verification and scope](docs/VERIFICATION.md)
for the commands to inspect individual results and the [recorded checks](verification/summary.json).

## Use in Lean

```lean
import YAND.Main

#check YAND.Target
#check YAND.main_theorem
#check YAND.Paper.quadratic_affine_normal
#print axioms YAND.main_theorem
```

[`YAND/Paper/`](YAND/Paper) contains the propositions and proofs corresponding
to the paper. [`AffineGeometry`](YAND/AffineGeometry) and [`Analysis`](YAND/Analysis)
develop the mathematical foundations. [`Core`](YAND/Core), [`Descent`](YAND/Descent)
and [`Convergence`](YAND/Convergence) develop the algorithm and its analysis.
Import `YAND` for the full library.

## Citation and license

Yi-Shuai Niu, Artan Sheshmani and Shing-Tung Yau (2026).
*[Yau's Affine Normal Descent: Algorithmic Framework and Convergence Analysis](https://arxiv.org/abs/2603.28448)*.
[arXiv:2603.28448](https://arxiv.org/abs/2603.28448) · [DOI](https://doi.org/10.48550/arXiv.2603.28448) · [BibTeX](CITATION.bib)

To cite [YAND-Lean v1.0.0](https://github.com/niuyishuai/YAND-Lean/tree/v1.0.0),
use [CITATION.cff](CITATION.cff). See [AUTHORS.md](AUTHORS.md) for credits.

The original code and documentation in this repository are licensed under the
[Apache License 2.0](LICENSE). Third-party materials retain their respective
licenses. See [NOTICE](NOTICE) and [third-party sources](THIRD_PARTY.md) for details.
