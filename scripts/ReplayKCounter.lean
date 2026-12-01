import Lean

/-! Kernel replay of every constant declared in a `KCounter.*` module, together with the
constants of the `KUnif.*` modules that `KCounter` imports, on top of an environment that
contains only the Mathlib modules that these modules import (in the style of lean4checker).
Adapted from `audit/standalone_verification/Replay.lean`.

Run from `kcounter_work` with `lake env lean --run scripts/Replay.lean` after
`lake build KCounter`. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mathlibMods : Array Name := #[`Mathlib.Computability.Halting,
    `Mathlib.GroupTheory.Congruence.Defs, `Mathlib.Algebra.FreeMonoid.Basic,
    `Mathlib.Computability.Reduce, `Mathlib.Computability.TuringMachine.ToPartrec,
    `Mathlib.SetTheory.Cardinal.NatCard, `Mathlib.Basic.Finite.Sum, `Mathlib.Tactic.FinCases,
    `Mathlib.Tactic.Common]
  let envK ← importModules #[{ module := `KCounter }] {} (trustLevel := 0)
  -- the modules of the environment other than KCounter/KUnif must all be Mathlib/core/deps
  -- (`Lake` is part of the Lean toolchain: Mathlib's text-based linter and `ImportGraph` import
  -- a few of its modules, and they are also in the environment of `KUnif` alone)
  let mut other : Array Name := #[]
  let mut kunifMods : Array Name := #[]
  for m in envK.header.moduleNames do
    if (`KUnif).isPrefixOf m then kunifMods := kunifMods.push m
    unless (`KCounter).isPrefixOf m || (`KUnif).isPrefixOf m do
      unless (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Lean).isPrefixOf m ||
          (`Std).isPrefixOf m || (`Batteries).isPrefixOf m || (`Aesop).isPrefixOf m ||
          (`Qq).isPrefixOf m || (`Plausible).isPrefixOf m || (`ProofWidgets).isPrefixOf m ||
          (`ImportGraph).isPrefixOf m || (`LeanSearchClient).isPrefixOf m ||
          (`Lake).isPrefixOf m do
        other := other.push m
  IO.println s!"modules in the KCounter environment: {envK.header.moduleNames.size}; \
    KUnif modules among them: {kunifMods}; \
    unexpected (not KCounter/KUnif/Mathlib/core/Lake/deps): {other}"
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  let mut nK : Nat := 0
  let mut nU : Nat := 0
  for (n, ci) in envK.constants.map₁.toList do
    let some idx := envK.getModuleIdxFor? n | continue
    let some m := envK.header.moduleNames[idx.toNat]? | continue
    if (`KCounter).isPrefixOf m then
      newConsts := newConsts.insert n ci
      nK := nK + 1
    else if (`KUnif).isPrefixOf m then
      newConsts := newConsts.insert n ci
      nU := nU + 1
  IO.println s!"constants to replay: {newConsts.size} ({nK} from KCounter.*, {nU} from KUnif.*)"
  let envM ← importModules (mathlibMods.map ({ module := · })) {} (trustLevel := 0)
  for n in [`KCounter.kUnification_undecidable_of_twoCounter,
      `KCounter.ReductionTheorem.reduction_one, `KCounter.Bridge.unifiable_iff_kunif,
      `KUnif.MainTheorem] do
    IO.println s!"{n} present in base env before replay: {envM.contains n}"
  let env' ← envM.toKernelEnv.replay newConsts
  for n in [`KCounter.kUnification_undecidable_of_twoCounter,
      `KCounter.ReductionTheorem.reduction_one, `KCounter.ReductionTheorem.reduction_two,
      `KCounter.SourceMachine.source_reduction_one, `KCounter.SourceMachine.source_reduction_two,
      `KCounter.Bridge.unifiable_iff_kunif, `KCounter.Bridge.sourceReach_iff_kunif_one] do
    IO.println s!"replay finished; {n} in replayed env: {(env'.find? n).isSome}"
