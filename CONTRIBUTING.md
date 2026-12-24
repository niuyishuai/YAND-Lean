# Contributing

Use English in documentation, comments and pull requests. Keep public
declarations in the `YAND` namespace and follow the existing module layout.

- Search the library, pinned Mathlib sources and relevant public Lean projects
  before introducing new definitions or proofs. Document the origin and license
  of adapted code and preserve the required attribution.
- Keep statements, proofs and independent checks separate. Include new modules
  in [YAND.lean](YAND.lean) and keep the [theorem index](docs/THEOREM_MAP.md)
  and [target map](verification/target-map.json) aligned with the sources.
- Preserve the stated hypotheses. Proof placeholders, additional axioms and
  weakened targets are outside the verification policy.
- Keep the toolchain and dependency lock fixed for unrelated changes.
- Run `python3 scripts/verify.py --jobs 2` and explain the mathematical scope
  of your change in the pull request.
