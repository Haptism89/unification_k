module

public import KMargins.Syntax
public import KMargins.BoundedPaths
public import KMargins.TwoBit
public import KMargins.Machine
public import KMargins.Modal
public import KMargins.Bits
public import KMargins.ReductionSyntax
public import KMargins.Stages
public import KMargins.Positive
public import KMargins.Negative
public import KMargins.Compiler
public import KMargins.Main
public import KMargins.Bridge
public import KMargins.Coding
public import KMargins.Computability
public import KMargins.External

/-!
# `KMargins`: unification in `K` from two-counter machines, with two variables

A third, independent proof that unification in the modal logic `K` is undecidable: a reduction of
the halting problem for deterministic two-counter machines started at the counters `(0, 0)` to
the unification problem for formulas in two variables (the downloaded formalization
`unification_jarebek`, namespace `KUnification` renamed to `KMargins`).

* `KMargins.halts_iff_K_unifiable` (`KMargins/Main.lean`): `M.Halts ↔ Unifiable (reduction M)`,
  proved without hypotheses.
* `KMargins.halts_iff_kUnif_unifiable` (`KMargins/Bridge.lean`):
  `M.Halts ↔ KUnif.Unifiable (toKUnif (reduction M))`, in the language of the main development.
* `KMargins.kUnification_undecidable_of_twoCounterHalting` (`KMargins/External.lean`):
  `TwoCounterHaltingUndecidable → KUnif.MainTheoremAllFormulas`.

**Dependence on an external theorem.** The undecidability of unification obtained here depends on
the proposition `KMargins.TwoCounterHaltingUndecidable` (Minsky 1967: the halting problem of
deterministic two-counter machines is undecidable). It is NOT proved in Lean and is NOT an axiom:
it is a hypothesis of `kUnification_undecidable_of_twoCounterHalting`. The unconditional proof of
`KUnif.MainTheoremAllFormulas` is the one of the main development (`KUnif.mainTheoremAllFormulas`).
-/
