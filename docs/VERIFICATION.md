# Verification and mathematical scope

## Reproduce the results

Use the pinned Lean 4.34.1 toolchain and the [locked dependencies](DEPENDENCIES.md).
Follow the [setup instructions](../README.md#build-and-verify) once. Run the following
commands from the repository root.

| Goal | Command |
| --- | --- |
| Build the library | `lake build` |
| Run the full verification | `python3 scripts/verify.py --jobs 2` |
| Build and run three core checks | `python3 scripts/verify.py --quick` |
| Inspect all 38 fields after a build | `lake env lean checks/Complete.lean` |
| Inspect module coverage and axioms after a build | `lake env lean checks/AllAxioms.lean` |
| Inspect exact line search, including Lemma 9.5 | `lake env lean checks/Exact.lean` |

The full verification builds the library and runs all 62 files in [checks](../checks).
The quick mode runs [Imports](../checks/Imports.lean), [AllAxioms](../checks/AllAxioms.lean)
and [Complete](../checks/Complete.lean) after the build. Reduce `--jobs` to 1 to
run the independent checks sequentially.

The [verification runner](../scripts/verify.py) records commands, exit codes, source
hashes, axiom counts and one log per command under `.verification/`. It compares
the inputs before and after the run. Use `--output PATH` to select a new directory.
The [CI workflow](../.github/workflows/lean.yml) runs the full procedure.

## What is checked

1. [`YAND.Target`](../YAND/Statement.lean) states the results independently of the
   paper-level proof modules. [`YAND.main_theorem`](../YAND/Main.lean#L36) supplies
   a proof of every field. The [theorem index](THEOREM_MAP.md) links the
   mathematical claims, proof terms and individual projection checks.
2. [`Complete.lean`](../checks/Complete.lean) checks the full theorem against the
   target and restates every projection with its type and hypotheses. The runner
   compares the names of these projections with the [target map](../verification/target-map.json).
3. [`AllAxioms.lean`](../checks/AllAxioms.lean) compares the loaded project modules
   with the source tree. It collects transitive axioms for their declarations,
   including declarations outside the `YAND` namespace. The allowed axioms are
   `propext`, `Classical.choice` and `Quot.sound`. The audit rejects `sorryAx`
   and any other axiom outside this list.

## Recorded verification

The [local verification summary](../verification/summary.json) covers a clean
build of 253 project modules, 62 check files, 38 target fields and 1,912 audited
declarations. It records the results obtained with the pinned dependencies.
To verify the exact release files before building, run `sha256sum -c SHA256SUMS`
on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

## Reading the mathematical statements

To review the hypotheses of a result, start with **Statement** in the
[theorem index](THEOREM_MAP.md), then follow **Proof** and **Check**.
The Lean statements specify the scope of verification.

- **Theorem 2.2.** Under local C³ regularity, a nonzero gradient, a positive
  definite tangent Hessian and localization of the entire slice, the ordinary
  centroid exists. The limit of `(g(C) - z) / (-C)` as `C` approaches zero from
  below is the analytic descent representative divided by the gradient norm.
  The result includes tangent dimension zero.
- **Theorem 4.1.** A nondegenerate tangent Hessian permits the analytic
  representative to be oriented by its negative normal component. This includes
  indefinite tangent Hessians.
- **Section 7.** The global results use the normalized direction `d`. The
  local Newton estimate and quadratic convergence concern the scaled step
  `p = η d` under the specified local step conditions. The theoretical
  iteration stops at exact stationarity and remains constant thereafter.
- **Section 9.** The geometric correspondence uses the induced volume on each
  slice plane. Positive rescaling transports the full set of exact minimizing
  steps, including empty sets and ties. Correspondence of actual iterates uses
  compatible step selection and stopping policies.
- **Appendix A.** The geometric constructions use derivatives, tangent data,
  volume forms and smooth structures under explicit orientation, dimension
  and nondegeneracy hypotheses.

The scope comprises the numbered theorems, lemmas and corollaries plus the
six supporting results. It excludes numerical implementations, floating-point
behavior and empirical performance comparisons.
