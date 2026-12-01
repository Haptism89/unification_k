import KCounter

/-!
Run with `lake env lean CheckKCounter.lean` after `lake build KCounter`.

Prints the definitions behind the statements of the second proof (two-counter machines), the main
statements, the bridge to `KUnif`, the external theorem `TwoCounterUndecidable` with the
conditional main theorem, and their axioms. Then checks that no declaration of the modules
`KCounter.*` depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

The second proof relies on an external theorem, the undecidability of two-counter machines
(Minsky 1967), which is stated in `KCounter/External.lean` as the hypothesis
`TwoCounterUndecidable` and not proved in Lean.
-/

open Lean Elab Command

/-! Formulas and semantics (`KCounter/ModalCore.lean`). -/
#print KCounter.Formula
#print KCounter.Sat
#print KCounter.Ground
#print KCounter.subst
#print KCounter.Valid
#print KCounter.Unifiable

/-! Machines (`KCounter/Machine.lean`, `KCounter/SourceMachine.lean`). -/
#print KCounter.Machine.Action
#print KCounter.Machine.Instr
#print KCounter.Machine.Config
#print KCounter.Machine.Program
#print KCounter.Machine.Fires
#print KCounter.Machine.Step
#print KCounter.Machine.Reach
#print KCounter.SourceMachine.Command
#print KCounter.SourceMachine.CommandFires
#print KCounter.SourceMachine.SourceStep
#print KCounter.SourceMachine.SourceReach
#print KCounter.SourceMachine.compile

/-! The input formulas (`KCounter/ReductionInput.lean`). -/
#print KCounter.ReductionInput.inputOne
#print KCounter.ReductionInput.inputTwo

/-! The main statements (`KCounter/ReductionTheorem.lean`, `KCounter/SourceMachine.lean`).
Universe levels are printed where `Unifiable` occurs: it is used with frames in `Type` (`.{0}`). -/
set_option pp.universes true in
#check @KCounter.ReductionTheorem.reduction_one
set_option pp.universes true in
#check @KCounter.ReductionTheorem.reduction_two
set_option pp.universes true in
#check @KCounter.SourceMachine.source_reduction_one
set_option pp.universes true in
#check @KCounter.SourceMachine.source_reduction_two
#check @KCounter.ReductionTheorem.reduction_bound_one
#check @KCounter.ReductionTheorem.reduction_bound_two
#check @KCounter.ReductionTheorem.reduction_uses_one
#check @KCounter.ReductionTheorem.reduction_uses_two
#check @KCounter.ReductionTheorem.reduction_admissibility

/-! The bridge to `KUnif` (`KCounter/Bridge.lean`). -/
#print KCounter.Bridge.toKUnif
set_option pp.universes true in
#check @KCounter.Bridge.unifiable_iff_kunif
#check @KCounter.Bridge.onlyP_inputOne
#check @KCounter.Bridge.reach_iff_kunif_one
#check @KCounter.Bridge.reach_iff_kunif_two
#check @KCounter.Bridge.sourceReach_iff_kunif_one
#check @KCounter.Bridge.sourceReach_iff_kunif_two

/-! Computability of the reduction (`KCounter/Computability.lean`). -/
#check @KCounter.Computability.computable_gnum_inputOne_compile

/-! The external theorem, NOT proved in Lean, and the conditional main theorem
(`KCounter/External.lean`). -/
#print KCounter.TwoCounterUndecidable
#print KUnif.MainTheorem
#check @KCounter.kUnification_undecidable_of_twoCounter

/-! Axioms. -/
#print axioms KCounter.ReductionTheorem.reduction_one
#print axioms KCounter.ReductionTheorem.reduction_two
#print axioms KCounter.SourceMachine.source_reduction_one
#print axioms KCounter.SourceMachine.source_reduction_two
#print axioms KCounter.ReductionTheorem.reduction_bound_one
#print axioms KCounter.ReductionTheorem.reduction_bound_two
#print axioms KCounter.ReductionTheorem.reduction_uses_one
#print axioms KCounter.ReductionTheorem.reduction_uses_two
#print axioms KCounter.ReductionTheorem.reduction_admissibility
#print axioms KCounter.Bridge.unifiable_iff_kunif
#print axioms KCounter.Bridge.onlyP_inputOne
#print axioms KCounter.Bridge.reach_iff_kunif_one
#print axioms KCounter.Bridge.reach_iff_kunif_two
#print axioms KCounter.Bridge.sourceReach_iff_kunif_one
#print axioms KCounter.Bridge.sourceReach_iff_kunif_two
#print axioms KCounter.Computability.computable_gnum_inputOne_compile
#print axioms KCounter.kUnification_undecidable_of_twoCounter

/-- Every declaration of the modules `KCounter.*` uses only the three standard axioms. -/
elab "#check_all_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless (`KCounter).isPrefixOf m do continue
    n := n + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    let other := axs.filter (fun a => !std.contains a)
    unless other.isEmpty do bad := bad.push (c, other)
  logInfo m!"checked {n} declarations of the modules KCounter.*; \
    declarations with other axioms: {bad.size} {bad.toList}"

#check_all_axioms
