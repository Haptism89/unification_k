import Lean

/-! Kernel replay of every constant declared in a `KMargins.*` module, on top of an environment
that contains only the modules outside `KMargins` that the library imports (Mathlib and `KUnif`),
in the style of lean4checker. Adapted from `audit/standalone_verification/Replay.lean`.

Run from the work folder: `lake env lean --run scripts/ReplayKMargins.lean`. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- the modules outside `KMargins` imported directly by the modules of `KMargins`
  let baseMods : Array Name := #[`Mathlib.Computability.Primrec.List, `KUnif.Basic,
    `KUnif.Numbering]
  let envK ← importModules #[{ module := `KMargins }] {} (trustLevel := 0)
  let mut unexpected : Array Name := #[]
  for m in envK.header.moduleNames do
    unless (`KMargins).isPrefixOf m || (`KUnif).isPrefixOf m do
      unless (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Lean).isPrefixOf m ||
          (`Std).isPrefixOf m || (`Batteries).isPrefixOf m || (`Aesop).isPrefixOf m ||
          (`Qq).isPrefixOf m || (`Plausible).isPrefixOf m || (`ProofWidgets).isPrefixOf m ||
          (`ImportGraph).isPrefixOf m || (`LeanSearchClient).isPrefixOf m ||
          -- `Lake` belongs to the Lean toolchain; Mathlib's text-based linter imports it
          (`Lake).isPrefixOf m do
        unexpected := unexpected.push m
  IO.println s!"modules in the KMargins environment: {envK.header.moduleNames.size}; \
    unexpected (not KMargins/KUnif/Mathlib/core/Lake/deps): {unexpected}"
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in envK.constants.map₁.toList do
    let some idx := envK.getModuleIdxFor? n | continue
    let some m := envK.header.moduleNames[idx.toNat]? | continue
    if (`KMargins).isPrefixOf m then newConsts := newConsts.insert n ci
  IO.println s!"KMargins constants to replay: {newConsts.size}"
  -- kinds of the constants: every theorem must come with its proof, and there must be no axiom
  let mut nThm := 0
  let mut nDef := 0
  let mut nAx := 0
  let mut nOther := 0
  for (_, ci) in newConsts.toList do
    match ci with
    | .thmInfo _ => nThm := nThm + 1
    | .defnInfo _ => nDef := nDef + 1
    | .axiomInfo _ => nAx := nAx + 1
    | _ => nOther := nOther + 1
  IO.println s!"theorems: {nThm}, definitions: {nDef}, axioms: {nAx}, other \
    (inductives, constructors, recursors, opaques, quotients): {nOther}"
  match newConsts.get? `KMargins.halts_iff_K_unifiable with
  | some (.thmInfo t) =>
    IO.println s!"KMargins.halts_iff_K_unifiable is a theorem; size of its proof term: \
      {t.value.approxDepth}/{t.value.sizeWithoutSharing}"
  | _ => IO.println "KMargins.halts_iff_K_unifiable: not a theorem with a proof"
  let envB ← importModules (baseMods.map ({ module := · })) {} (trustLevel := 0)
  let mut kmInBase : Nat := 0
  for m in envB.header.moduleNames do
    if (`KMargins).isPrefixOf m then kmInBase := kmInBase + 1
  IO.println s!"KMargins modules in the base environment: {kmInBase}"
  let checks := [`KMargins.halts_iff_K_unifiable, `KMargins.halts_iff_kUnif_unifiable,
    `KMargins.kUnification_undecidable_of_twoCounterHalting]
  for n in checks do
    IO.println s!"{n} present in base env before replay: {envB.contains n}"
  let env' ← envB.toKernelEnv.replay newConsts
  for n in checks do
    IO.println s!"{n} in replayed env: {(env'.find? n).isSome}"
  IO.println "replay finished"
