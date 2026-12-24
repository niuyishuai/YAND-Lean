import YAND
import Lean.Util.CollectAxioms

/-!
Run from the project root to verify complete module coverage and the transitive
axioms of every declaration defined by this library, including declarations
outside the YAND namespace. The audit uses the pinned Lean 4.34.1 APIs.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let files ← ("YAND" : System.FilePath).walkDir
  let mut expected := #[`YAND]
  for path in files do
    if path.extension == some "lean" && !(← path.isDir) then
      expected := expected.push ((path.withExtension "").components.foldl Name.str .anonymous)
  let loaded := env.header.modules.map (·.module) |>.filter ((`YAND).isPrefixOf ·)
  let omitted := expected.filter fun name => !loaded.contains name
  let stale := loaded.filter fun name => !expected.contains name
  unless omitted.isEmpty && stale.isEmpty do
    throwError m!"Project module coverage mismatch: omitted={omitted}, stale={stale}"
  logInfo m!"LEAN MODULE COVERAGE PASSED: {loaded.size} project modules."
  let names := env.constants.toList.filterMap fun (name, _) =>
    let fromProject := (env.getModuleIdxFor? name).any fun idx =>
      (env.header.modules[idx]?).any fun mod => (`YAND).isPrefixOf mod.module
    if (`YAND).isPrefixOf name || fromProject then some name else none
  if names.isEmpty then
    throwError "No project declarations found; audit did not run."
  -- Classical baseline. Tighten this AND the Python policy for constructive goals.
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names.toArray.qsort Name.lt do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError m!"Unexpected axioms for {name}: {unexpected}"
    logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  logInfo m!"PROJECT AXIOM AUDIT PASSED: {names.length} declarations."
