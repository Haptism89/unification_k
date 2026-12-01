/- This second proof relies on an external theorem, the undecidability of two-counter machines
(Minsky 1967), which is stated in KCounter/External.lean as the hypothesis TwoCounterUndecidable
and not proved in Lean. -/
module

public import KCounter.ModalCore
public import KCounter.Selector
public import KCounter.GroundSelector
public import KCounter.Machine
public import KCounter.ModalLists
public import KCounter.Codes
public import KCounter.Simulation
public import KCounter.ReductionInput
public import KCounter.Occurrence
public import KCounter.Compression
public import KCounter.Countermodel
public import KCounter.RankCompression
public import KCounter.ReductionTheorem
public import KCounter.Correspondence
public import KCounter.SourceMachine
public import KCounter.Bridge
public import KCounter.Computability
public import KCounter.External

/-!
# Second proof: two-counter machines

A reduction from reachability for two-counter machines to unification in the modal logic `K`,
with one variable (`inputOne`, occurrence depth at most 8) and with two variables (`inputTwo`,
occurrence depth at most 4): `ReductionTheorem.reduction_one`, `ReductionTheorem.reduction_two`,
and for programs of the usual commands `SourceMachine.source_reduction_one`,
`SourceMachine.source_reduction_two`. `KCounter/Bridge.lean` connects it with the main
development `KUnif`.

**This second proof relies on an external theorem, the undecidability of two-counter machines
(Minsky 1967), which is stated in `KCounter/External.lean` as the hypothesis
`TwoCounterUndecidable` and not proved in Lean.** From it, `kUnification_undecidable_of_twoCounter`
derives `KUnif.MainTheorem`. Without that hypothesis, this library proves the reduction only.
-/
