import Lean

/-! Kernel replay of every constant declared in a `KUnif.*` module, on top of an environment
that contains only the Mathlib modules that `KUnif` imports (in the style of lean4checker). -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mathlibMods : Array Name := #[`Mathlib.Computability.Halting,
    `Mathlib.GroupTheory.Congruence.Defs, `Mathlib.Algebra.FreeMonoid.Basic,
    `Mathlib.Computability.Reduce, `Mathlib.Computability.TuringMachine.ToPartrec,
    `Mathlib.SetTheory.Cardinal.NatCard, `Mathlib.Basic.Finite.Sum, `Mathlib.Tactic.FinCases]
  let envK ← importModules #[{ module := `KUnif }] {} (trustLevel := 0)
  -- the non-KUnif modules that the KUnif environment contains must all be Mathlib/core/deps
  let mut nonK : Array Name := #[]
  for m in envK.header.moduleNames do
    unless (`KUnif).isPrefixOf m do
      unless (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Lean).isPrefixOf m ||
          (`Std).isPrefixOf m || (`Batteries).isPrefixOf m || (`Aesop).isPrefixOf m ||
          (`Qq).isPrefixOf m || (`Plausible).isPrefixOf m || (`ProofWidgets).isPrefixOf m ||
          (`ImportGraph).isPrefixOf m || (`LeanSearchClient).isPrefixOf m ||
          (`Lake).isPrefixOf m do
        nonK := nonK.push m
  IO.println s!"modules in the KUnif environment: {envK.header.moduleNames.size}; \
    unexpected (not KUnif/Mathlib/core/Lake/deps): {nonK}"
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in envK.constants.map₁.toList do
    let some idx := envK.getModuleIdxFor? n | continue
    let some m := envK.header.moduleNames[idx.toNat]? | continue
    if (`KUnif).isPrefixOf m then newConsts := newConsts.insert n ci
  IO.println s!"KUnif constants to replay: {newConsts.size}"
  let envM ← importModules (mathlibMods.map ({ module := · })) {} (trustLevel := 0)
  for n in [`KUnif.mainTheorem, `KUnif.prop_3_12, `KUnif.markov_post] do
    IO.println s!"{n} present in base env before replay: {envM.contains n}"
  let env' ← envM.toKernelEnv.replay newConsts
  IO.println s!"replay finished; mainTheorem in replayed env: {env'.find? `KUnif.mainTheorem |>.isSome}"
