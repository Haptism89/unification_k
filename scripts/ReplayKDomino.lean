import Lean

/-! Kernel replay of every constant declared in a `KDomino.*` module, together with every
constant of the `KUnif.*` modules that `KDomino` imports, on top of an environment that contains
only the Mathlib modules imported by these modules (in the style of lean4checker). Adapted from
`scripts/ReplayKUnif.lean`.

Run from the work folder: `lake env lean --run scripts/ReplayKDomino.lean`. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- the Mathlib modules imported directly by the modules of `KDomino` and by the `KUnif`
  -- modules that `KDomino` imports
  let mathlibMods : Array Name := #[`Mathlib.Computability.Halting,
    `Mathlib.Computability.Reduce, `Mathlib.GroupTheory.Congruence.Defs,
    `Mathlib.Algebra.FreeMonoid.Basic, `Mathlib.Computability.Primrec.List,
    `Mathlib.Data.Nat.Bitwise, `Mathlib.Data.Nat.Find, `Mathlib.Tactic.FinCases]
  let envK ← importModules #[{ module := `KDomino }] {} (trustLevel := 0)
  let mut unexpected : Array Name := #[]
  let mut kunifMods : Array Name := #[]
  for m in envK.header.moduleNames do
    if (`KUnif).isPrefixOf m then kunifMods := kunifMods.push m
    unless (`KDomino).isPrefixOf m || (`KUnif).isPrefixOf m do
      unless (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Lean).isPrefixOf m ||
          (`Std).isPrefixOf m || (`Batteries).isPrefixOf m || (`Aesop).isPrefixOf m ||
          (`Qq).isPrefixOf m || (`Plausible).isPrefixOf m || (`ProofWidgets).isPrefixOf m ||
          (`ImportGraph).isPrefixOf m || (`LeanSearchClient).isPrefixOf m ||
          -- `Lake` belongs to the Lean toolchain; Mathlib's text-based linter imports it
          (`Lake).isPrefixOf m do
        unexpected := unexpected.push m
  IO.println s!"modules in the KDomino environment: {envK.header.moduleNames.size}; \
    unexpected (not KDomino/KUnif/Mathlib/core/Lake/deps): {unexpected}"
  IO.println s!"KUnif modules imported by KDomino: {kunifMods}"
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut nDomino := 0
  let mut nKUnif := 0
  let mut nDominoThm := 0
  let mut nDominoDef := 0
  for (n, ci) in envK.constants.map₁.toList do
    let some idx := envK.getModuleIdxFor? n | continue
    let some m := envK.header.moduleNames[idx.toNat]? | continue
    if (`KDomino).isPrefixOf m then
      newConsts := newConsts.insert n ci
      nDomino := nDomino + 1
      match ci with
      | .thmInfo _ => nDominoThm := nDominoThm + 1
      | .defnInfo _ => nDominoDef := nDominoDef + 1
      | _ => pure ()
    else if (`KUnif).isPrefixOf m then
      newConsts := newConsts.insert n ci
      nKUnif := nKUnif + 1
  IO.println s!"constants to replay: {newConsts.size} (KDomino: {nDomino}, of which \
    {nDominoThm} theorems and {nDominoDef} definitions; KUnif: {nKUnif})"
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
  let envM ← importModules (mathlibMods.map ({ module := · })) {} (trustLevel := 0)
  let mut ownInBase : Nat := 0
  for m in envM.header.moduleNames do
    if (`KDomino).isPrefixOf m || (`KUnif).isPrefixOf m then ownInBase := ownInBase + 1
  IO.println s!"KDomino/KUnif modules in the base environment: {ownInBase}"
  let checks := [`KDomino.domino_reduction_one_variable, `KDomino.computable_reductionCode,
    `KDomino.main_of_dominoUndecidable, `KDomino.mainAllFormulas_of_dominoUndecidable,
    `KDomino.mainPromise_of_dominoUndecidable]
  for n in checks do
    IO.println s!"{n} present in base env before replay: {envM.contains n}"
  let env' ← envM.toKernelEnv.replay newConsts
  for n in checks do
    IO.println s!"{n} in replayed env: {(env'.find? n).isSome}"
  IO.println "replay finished"
