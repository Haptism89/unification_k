# Unification for modal logic K is undecidable: standalone Lean formalization

A Lean 4 formalization of the paper *Unification for modal logic K is undecidable*
(`note_2026-12-01.pdf`, the version of 1 December 2026). It imports nothing but Mathlib, states the main theorem as the paper does, and uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

The repository contains four Lean proofs, each importing only Mathlib (and, for the second, third
and fourth, the definitions of the first):

- `KUnif`: the proof of the note, from the word problem for finitely presented monoids. It proves
  the main theorem with no hypothesis.
- `KCounter`: a second proof, from reachability for two-counter machines, with formulas in one
  variable (section *Second proof* below).
- `KMargins`: a third proof, from the halting problem for two-counter machines, with formulas in
  two variables (section *Third proof* below).
- `KDomino`: a fourth proof, from the domino problem (tilings by Wang-type tiles), with formulas in
  one variable (section *Fourth proof* below).

The second and third proofs rely on an external theorem, the undecidability of two-counter
machines (Minsky 1967), and the fourth on the undecidability of the domino problem (Berger 1966).
Each is stated as an explicit hypothesis and not proved in this repository.
Further consequences that follow immediately are collected, as proof candidates that are not
formalized, in `docs/proof_candidates.md`.

## Use of AI

This formalization is AI-driven. Like the proof in the note, it was produced by AI models (ChatGPT
and Claude) in an intensive collaboration guided by the author, see the section *Use of AI* of the
note. The extraction of this Mathlib-only version from an earlier formalization in a larger library,
and its independent check, were done by the author together with Claude. The second, third and fourth proofs were
obtained by AI models in the same collaboration. The models wrote their first Lean versions in an
environment without Lean. The author together with Claude then compiled them with Lean 4.36 and
Mathlib, repaired and completed them, and checked them with Lean: every file builds, only the
standard axioms are used, and the kernel replay passes.

## Building

- Toolchain: Lean 4.36.0, Mathlib v4.36.0 (`lean-toolchain`, `lake-manifest.json`).

To build and check, with `elan` installed:

```
cd unification_lean
lake exe cache get      # downloads the compiled Mathlib
lake build              # builds KUnif, KCounter, KMargins and KDomino
lake env lean Check.lean
lake env lean CheckKCounter.lean
lake env lean CheckKMargins.lean
lake env lean CheckKDomino.lean
lake env lean --run scripts/ReplayKUnif.lean     # kernel replays, one for each proof
lake env lean --run scripts/ReplayKCounter.lean
lake env lean --run scripts/ReplayKMargins.lean
lake env lean --run scripts/ReplayKDomino.lean
```

`Check.lean` prints the definitions behind the statement, the main statements and their axioms,
and checks that none of the 1355 declarations of the modules `KUnif.*` uses an axiom other than
the three above.

## The statement

`KUnif/Statement.lean` imports only Mathlib. It defines formulas (with the constants `⊤` and `⊥`),
substitution, the variables of a formula, Kripke models and truth, validity in a frame, the logic
`K` as the set of formulas valid in every Kripke frame (a non-empty type `W` with a relation `R`),
unifiability, formulas in the single variable `p = p₀` and the Gödel numbering of formulas (Polish
notation, numbered by Mathlib's `Encodable (List ℕ)`). No proof calculus is used anywhere. The
main theorem, `KUnif/Main.lean:43`:

```lean
theorem kUnification_undecidable_oneVar :
    ¬ ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ OnlyP φ ∧ Unifiable φ
```

`Main.lean` also proves `mainTheorem : MainTheorem := kUnification_undecidable_oneVar`, where
`MainTheorem` is this proposition as defined in `Statement.lean`. Two further forms are proved in
the same way, and stated in `Statement.lean` as `MainTheoremAllFormulas` and `MainTheoremPromise`.

```lean
theorem kUnification_undecidable :
    ¬ ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ Unifiable φ

theorem kUnification_undecidable_oneVar_promise :
    ¬ ∃ f : ℕ → Bool, Computable f ∧
      ∀ φ : Formula, OnlyP φ → (f (gnum φ) = true ↔ Unifiable φ)
```

The last one says that no algorithm decides unifiability even if it only has to be correct on the
Gödel numbers of one-variable formulas.

## Files

| File | Lines | Content |
|---|---:|---|
| `KUnif/Statement.lean` | 143 | definitions of Section 2 used by the theorem, statement of Theorem 3.13 |
| `KUnif/Basic.lean` | 250 | Fact 2.1, validity, unifiability, `K` does not depend on the universe |
| `KUnif/Presentation.lean` | 205 | Definition 2.3, steps, Fact 2.4, renaming of letters, the presented monoid |
| `KUnif/Defs.lean` | 205 | Definitions 3.1, 3.2 and 3.8, the translation `Φ_{u,v}` |
| `KUnif/Semantics.lean` | 237 | truth of the defined connectives, ground formulas |
| `KUnif/Countermodel.lean` | 441 | Definition 3.3, Lemma 3.4 |
| `KUnif/Equations.lean` | 339 | Lemma 3.5, Lemma 3.9 |
| `KUnif/Locality.lean` | 78 | Fact 3.10 |
| `KUnif/QuasiKernel.lean` | 291 | Definition 3.6, Lemma 3.7 |
| `KUnif/Compression.lean` | 270 | Lemma 3.11 |
| `KUnif/Reduction.lean` | 102 | Proposition 3.12, `Φ_{u,v}` has one variable |
| `KUnif/Computability.lean` | 410 | the coding, `Φ_{u,v}` can be computed |
| `KUnif/PostMarkov.lean` | 1051 | Theorem 2.5 (Markov, Post) from Mathlib's halting problem |
| `KUnif/Main.lean` | 101 | Theorem 3.13 |
| `KUnif/Numbering.lean` | 427 | the numbering `gnum`: its range is decidable, the two forms of Theorem 3.13 are equivalent |
| `KUnif/Examples.lean` | 132 | Example 2.6 |
| `KUnif.lean` | 18 | imports all modules |
| `Check.lean` | 70 | statements and axioms |

Every file uses the Lean module system and imports only Mathlib or other `KUnif` modules.

## From the paper to Lean

All places are in `KUnif/`.

| Paper | Lean | Place |
|---|---|---|
| formulas, `¬`, `◇`, `↔`, substitution | `Formula`, `Formula.neg`, `.dia`, `.iff`, `.subst` | Statement:29, 62 |
| Kripke model, truth, validity in a frame, `K` | `Sat`, `ValidIn`, `K` | Statement:77, 87, 92 |
| `K` for frames in every universe | `mem_K_iff_univ` | Basic:217 |
| ground, `A(ψ)`, `□ⁿ`, `◇ⁿ`, `xRⁿy` | `Ground`, `inst`, `boxIt`, `diaIt`, `pathN` | Defs:51, 67, 82, 87, Semantics:22 |
| Fact 2.1 | `sat_subst` | Basic:121 |
| Definition 2.2 | `Unifiable` | Statement:98 |
| formulas in one variable | `OnlyP` | Statement:102 |
| Definition 2.3 (`≈_P`, presented monoid) | `WordEq`, `wordSetoid` and `mAct` | Presentation:37, 185, 190 |
| step | `Step` | Presentation:31 |
| Fact 2.4 | `wordEq_iff_conGen` | Presentation:92 |
| Theorem 2.5 | `markov_post` | PostMarkov:1008 |
| Example 2.6 | `Nice.nice`, `depthBound_nice`, `vdepth_axiomA_nice`, `wordEq_head`, `three_elements`, `wordEq_abb_a`, `not_wordEq_ab_ba`, `unifiable_abb_a`, `not_unifiable_ab_ba` | Examples:33–127 |
| `Σ`, `m`, `L`, `d` | `Fin k` or the letters `0, …, k-1`, `k + 3`, `maxRelLen`, `depthBound` | Defs:143, 147, 160 |
| Definition 3.1 | `beta`, `mu`, `deltaF`, `tbox` (`□(δ → ·)`), `lbox`, `wbox` | Defs:94–123 |
| Definition 3.2 | `axiomA`, `targetD`, `gammaF`, `phiF`, and `phiFin` for `Σ = Fin k` | Defs:128, 133, 138, 154, 202 |
| Definition 3.3 | `CWorld`, `CWorld.rel` | Countermodel:41, 53 |
| Lemma 3.4 | `not_unifiable_of_not_wordEq_fin`, `not_unifiable_of_not_wordEq` | Countermodel:408, 432 |
| Lemma 3.5 | `equations` | Equations:329 |
| `C_j`, `C_*`, `σ(p)` | `instPairs`, `instClasses`, `compSigma` | Compression:31, 36, 40 |
| `H`, `H²` | `hRel`, `hRel_comp` | QuasiKernel:103, 231 |
| Definition 3.6 | `Independent`, `IsQuasiKernel` | QuasiKernel:34, 39 |
| Lemma 3.7 | `lemma_3_7` (`⟨E⟩` is `ediaF`, `G` is `qkF`, quasi-kernel `qkF_isQuasiKernel`) | QuasiKernel:277 (49, 65, 220) |
| Definition 3.8 | `vdepth` | Defs:56 |
| `⊨_K δ → (¬μ₀ ∧ ◇μ₀)` | `delta_hub` | Equations:70 |
| Lemma 3.9 (i), (ii) | `axiomA_relativized`, `vdepth_axiomA_le` | Equations:113, 199 |
| Fact 3.10 | `sat_subst_congr_local` | Locality:57 |
| Lemma 3.11 | `lemma_3_11` (`compression` for any `A`) | Compression:256 (152) |
| Lemmas 3.5 and 3.11: a unifier with `σ(p)` ground | `exists_ground_unifier_fin`, `exists_ground_unifier` | Reduction:79, 27 |
| Proposition 3.12 | `prop_3_12` (`Σ = Fin k`), `wordEq_iff_unifiable` (letters `0, …, k-1`) | Reduction:87, 38 |
| `Φ_{u,v}` contains no variable but `p` | `onlyP_phiFin`, `onlyP_phiF` | Reduction:98, 65 |
| `Φ_{u,v}` can be computed | `computable_gnum_phiFin` (`primrec_code_phiF`) | Main:33 (Computability:400) |
| Theorem 3.13 | `kUnification_undecidable_oneVar` | Main:43 |
| Theorem 3.13, all formulas, promise form | `kUnification_undecidable`, `kUnification_undecidable_oneVar_promise` | Main:60, 77 |

## Differences from the paper

1. **Letters.** The letter `a_i` of the paper is `i - 1`, so `μ_{i+1}` for `a_i` is `mu k (a + 2)`
   with `a = i - 1`. Presentations come in two forms: over the alphabet `Fin k`, as in
   `prop_3_12` and in Theorem 3.13, and over the numbers `0, …, k-1` (`PresBelow k P`), as in
   Lemma 3.5. A presentation is a list of pairs of words, hence finite.
2. **Finite conjunctions.** `⋀` and `⋁` are taken over lists and nested to the right,
   `φ₁ ∧ (φ₂ ∧ … ∧ φₙ)`. The paper leaves the order and the bracketing open. As in the paper, the
   empty conjunction is `⊤` and the empty disjunction is `⊥`. With this reading `Φ_{u,v}` is the
   formula of Definition 3.2, with `χ = ◇β_{k+2}` and `Γ(p)` in the displayed shape.
3. **Frames.** The worlds form a type `W : Type`, the counterpart of a set. By `mem_K_iff_univ`
   frames in any universe give the same `K`.
4. **`≈_P`.** It is defined by steps (`WordEq`), and Fact 2.4 proves that this is the least
   congruence on the free monoid containing `P` (Mathlib's `conGen`).
5. **Depth.** Definition 3.8 gives a depth to each occurrence. Lean computes the largest depth of
   an occurrence of a variable (`vdepth`), so every occurrence has depth at most `n` iff
   `vdepth φ ≤ n`. The paper uses depth only in this form.
6. **Inside the proofs.** The formulas `C_j` and `⟨E⟩λ` differ from the displays of the paper in
   bracketing, and `C₁` is `¬A(θ₁)` without the empty conjunction. `x E y` is defined as
   `x H y` and some class holds at `x` but not at `y`, which is the paper's relation when the
   classes partition the worlds. Lemma 3.7, Fact 3.10 and Lemma 3.11 are proved in more general
   forms (`qk_agreement`, `sat_congr_local`, `compression`), from which the paper's forms follow.
7. **Algorithms.** "Algorithm" is read as Mathlib's computability: a set of natural numbers is
   decidable iff it is `ComputablePred`. The numbering is a reasonable one
   (`KUnif/Numbering.lean`): it is decidable, by a primitive recursive procedure, whether a number
   is the Gödel number of a formula in `p` (`computablePred_range_gnum_onlyP`). Hence the set form
   and the promise form of Theorem 3.13 are equivalent (`mainTheorem_iff_promise`). Moreover
   formulas carry a `Primcodable` structure whose encoding is `gnum` (`encode_eq_gnum`), and under
   it the constructors of formulas are primitive recursive (`primrec_var`, …, `primrec_box`).
8. **Theorem 2.5.** The proof uses Mathlib's halting problem, Mathlib's simulation of partial
   recursive functions by Turing machines (`PartrecToTM2`, `TM2to1`, `TM1to0`) and the Thue
   system of a Turing machine (Post's method). The presentation obtained is not written out.

The informal explanations of Section 3, Figure 1 and the remarks after Definition 3.1 are not
stated as separate results. Where a proof needs them, they are proved inside it.

## Axioms

```
'KUnif.kUnification_undecidable_oneVar' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.kUnification_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.mainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.mainTheoremAllFormulas' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.mainTheoremPromise' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.kUnification_undecidable_oneVar_promise' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.prop_3_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.wordEq_iff_unifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.markov_post' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.wordEq_iff_conGen' depends on axioms: [propext, Quot.sound]
'KUnif.lemma_3_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.not_unifiable_of_not_wordEq_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.mem_K_iff_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.computablePred_range_gnum_onlyP' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.computablePred_range_gnum' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.mainTheorem_iff_promise' depends on axioms: [propext, Classical.choice, Quot.sound]
'KUnif.primrec_gnum' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 1355 declarations of the modules KUnif.*; declarations with other axioms: 0 []
```

The sources contain no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`
or `debug.proofAsSorry`.

## Second proof: two-counter machines

The library `KCounter` (folder `KCounter/`, root `KCounter.lean`, a second `[[lean_lib]]` in
`lakefile.toml`) is a second, independent formalization: a reduction from reachability for
two-counter machines to unification in `K`. Its first version, 15 modules for Lean 4.28
(the download `unification_counter_machine.zip`), was written by AI models in an environment
without Lean. We compiled it with Lean 4.36.0 and Mathlib v4.36.0, repaired it and checked it. It imports only Lean core, Mathlib, its own modules
and, in `Bridge.lean`, `Computability.lean` and `External.lean`, modules of `KUnif`. No `KUnif`
file and not `Check.lean` was changed.

**This second proof relies on an external theorem, the undecidability of two-counter machines
(Minsky 1967), which is stated in KCounter/External.lean as the hypothesis TwoCounterUndecidable
and not proved in Lean.**

### Building

```
lake build KCounter
lake env lean CheckKCounter.lean         # statements, axioms, check of all KCounter.* declarations
lake env lean --run scripts/ReplayKCounter.lean  # kernel replay
```

### What is proved

Formulas are built from `bot`, `var n`, `neg`, `conj` and `dia` (`KCounter/ModalCore.lean`);
`Valid.{u} f` says that `f` is true at every world of every model whose worlds form a type
`W : Type u` (the empty type included), and `Unifiable.{u} f := ∃ s, Valid.{u} (subst s f)`.
A program is a list of instructions with six kinds of branches (`Machine.Fires`), `Reach` is the
reflexive transitive closure of a step. `Command` has `inc1`, `inc2`, `test1 positive zero`,
`test2 positive zero` and `halt`, `SourceReach` is reachability for a list of commands and
`compile` translates commands into branches. For an `Instance` `x` (a program and two
configurations), `accepts x` is `Reach x.machine x.start x.target`, `reduceOne x` is
`inputOne x.machine x.start x.target` and `reduceTwo x` is `inputTwo …`. `Bound d f` says that
every occurrence of a variable in `f` lies under at most `d` diamonds.

```lean
-- KCounter/ReductionTheorem.lean
theorem reduction_one (x : Instance) : accepts x ↔ Unifiable.{0} (reduceOne x)
theorem reduction_two (x : Instance) : accepts x ↔ Unifiable.{0} (reduceTwo x)
theorem reduction_bound_one (x : Instance) : Bound 8 (reduceOne x)
theorem reduction_bound_two (x : Instance) : Bound 4 (reduceTwo x)
theorem reduction_uses_one (x : Instance) : UsesOnly (fun n => n = 0) (reduceOne x)
theorem reduction_uses_two (x : Instance) : UsesOnly (fun n => n ≤ 1) (reduceTwo x)
theorem reduction_admissibility (x : Instance) :
    AdmissibleToBottom (reduceOne x) ↔ ¬ accepts x

-- KCounter/SourceMachine.lean
theorem source_reduction_one (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ Unifiable.{0} (inputOne (compile P) a b)
theorem source_reduction_two (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ Unifiable.{0} (inputTwo (compile P) a b)
```

The bridge (`KCounter/Bridge.lean`) translates formulas by `toKUnif` (`bot ↦ bot`,
`var n ↦ var n`, `neg a ↦ imp a bot`, `conj ↦ and`, `dia ↦ KUnif.Formula.dia`) and proves:

```lean
theorem unifiable_iff_kunif (f : Formula) : Unifiable.{0} f ↔ KUnif.Unifiable (toKUnif f)
theorem onlyP_inputOne (P : Program) (a b : Config) : KUnif.OnlyP (toKUnif (inputOne P a b))
theorem reach_iff_kunif_one (P : Program) (a b : Config) :
    Reach P a b ↔ KUnif.Unifiable (toKUnif (inputOne P a b))
theorem reach_iff_kunif_two (P : Program) (a b : Config) :
    Reach P a b ↔ KUnif.Unifiable (toKUnif (inputTwo P a b))
theorem sourceReach_iff_kunif_one (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ KUnif.Unifiable (toKUnif (inputOne (compile P) a b))
theorem sourceReach_iff_kunif_two (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ KUnif.Unifiable (toKUnif (inputTwo (compile P) a b))
```

For the direction from `KUnif` to `KCounter` the unifier is translated back by `ofKUnif`. The two
notions of validity differ only in the empty frame (allowed in `KCounter.Valid`, excluded in
`KUnif.K`), where every formula is true.

The reduction is computable (`KCounter/Computability.lean`, with `Primcodable` structures on
configurations as triples of numbers, on commands as a sum type, and on programs as lists of
pairs):

```lean
theorem computable_gnum_inputOne_compile :
    Computable fun x : SourceProgram × Config × Config =>
      KUnif.gnum (toKUnif (inputOne (compile x.1) x.2.1 x.2.2))
```

The external theorem and the conditional main theorem (`KCounter/External.lean`):

```lean
def TwoCounterUndecidable : Prop :=
  ¬ ComputablePred fun x : SourceProgram × Config × Config => SourceReach x.1 x.2.1 x.2.2

theorem kUnification_undecidable_of_twoCounter (h : TwoCounterUndecidable) :
    KUnif.MainTheorem
```

`TwoCounterUndecidable` is a definition, not an axiom. Its docstring gives the sources (M. L.
Minsky, *Computation: Finite and Infinite Machines*, 1967, sections 11 and 14; A. Dudenhefner,
FSCD 2022, Definition 2 and Theorem 6, mechanized in the Coq Library of Undecidability Proofs) and
explains why the halting problem reduces to this form of reachability (empty both counters, then
enter a fresh final state).

### What is not proved

The undecidability of reachability for two-counter machines is not proved in Lean: it is the
hypothesis `TwoCounterUndecidable`. Without it, `KCounter` is a verified reduction only (with a
verified computable reduction map); `KUnif.MainTheorem` follows from it by
`kUnification_undecidable_of_twoCounter`. The first proof (`KUnif`) proves `KUnif.MainTheorem`
without any hypothesis. As in the download, `reduction_to_derivability` takes the soundness and
completeness of a proof system for `K` as a hypothesis, and `decider_pullback` is a statement
about Boolean functions, not about computability.

### Files

| File | Lines | Content |
|---|---:|---|
| `KCounter/ModalCore.lean` | 256 | formulas, `Sat`, `Ground`, `subst`, `Valid`, `Unifiable`, `Bound`, locality |
| `KCounter/Selector.lean` | 146 | quasi-kernel recursion on arbitrary relations |
| `KCounter/GroundSelector.lean` | 291 | the selector as a ground formula |
| `KCounter/Machine.lean` | 80 | `Action`, `Instr`, `Config`, `Program`, `Fires`, `Step`, `Reach` |
| `KCounter/ModalLists.lean` | 163 | finite conjunctions, the agreement formula |
| `KCounter/Codes.lean` | 184 | tags, numerals, observations |
| `KCounter/Simulation.lean` | 196 | machine rules, one-step simulation |
| `KCounter/ReductionInput.lean` | 189 | `inputOne`, `inputTwo`, substitution |
| `KCounter/Occurrence.lean` | 201 | occurrence depth, guarded locality |
| `KCounter/Compression.lean` | 297 | one-variable unifier |
| `KCounter/Countermodel.lean` | 626 | countermodel, `Reach P a b ↔ Unifiable.{0} (inputOne P a b)` |
| `KCounter/RankCompression.lean` | 315 | two-variable unifier |
| `KCounter/ReductionTheorem.lean` | 139 | main statements |
| `KCounter/Correspondence.lean` | 132 | finite-support substitutions, uniform countermodels |
| `KCounter/SourceMachine.lean` | 149 | `Command`, `CommandFires`, `SourceReach`, `compile` |
| `KCounter/Bridge.lean` | 171 | `toKUnif`, the bridge theorems |
| `KCounter/Computability.lean` | 636 | the reduction map is primitive recursive |
| `KCounter/External.lean` | 71 | `TwoCounterUndecidable`, the conditional main theorem |
| `KCounter.lean` | 39 | imports all modules, marks the external theorem |
| `CheckKCounter.lean` | 115 | statements and axioms |
| `scripts/ReplayKCounter.lean` | 61 | kernel replay |

### Changes with respect to the download

No definition and no statement of a main result was changed: `Formula`, `Sat`, `Ground`,
`subst`, `Valid`, `Unifiable`, `Action`, `Instr`, `Config`, `Program`, `Fires`, `Step`, `Reach`,
`Command`, `CommandFires`, `SourceReach`, `compile`, `inputOne`, `inputTwo` (with all definitions
they use) and `reduction_one`, `reduction_two`, `source_reduction_one`, `source_reduction_two`,
`reduction_bound_one`, `reduction_bound_two`, `reduction_uses_one`, `reduction_uses_two`,
`reduction_admissibility` have the text of the download. The changes are:

1. Every file uses the module system (`module`, `public import`, `@[expose] public section`).
   `import Lean` in `ModalCore.lean` became `public import Mathlib.Tactic.Common`, since
   `by_contra` is not a tactic of Lean core.
2. Repaired proofs: `Compression.entries_ground` (an argument left to unification is given),
   `Countermodel.idx_lt` (`unfold idx; split` replaced by `change …; split_ifs`),
   `Countermodel.obs_plain`, `obs_plus1`, `obs_plus2`, `obs_zero1`, `obs_zero2` (the two formulas
   passed to `obs_exact` are given), `RankCompression.earlier_total` (hypotheses shadowed by
   `rcases` renamed), `Correspondence.finitePatch_support` and `subst_patch` (the deprecated
   `if_neg`, `if_pos` replaced by `ite_eq_right`, `ite_eq_left`).
3. For the linters: `tac <;> rfl` became `tac` followed by `rfl` (eight times in
   `ReductionInput.lean`, once in `Countermodel.lean`), and the declaration of `Command` is
   preceded by `set_option linter.constructorNameAsVariable false in`, so that its fields keep
   the names `positive` and `zero` of the download.
4. New files: `Bridge.lean`, `Computability.lean`, `External.lean`, `CheckKCounter.lean`,
   `scripts/ReplayKCounter.lean`.

### Axioms

`lake env lean CheckKCounter.lean`:

```
'KCounter.ReductionTheorem.reduction_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.ReductionTheorem.reduction_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.SourceMachine.source_reduction_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.SourceMachine.source_reduction_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.ReductionTheorem.reduction_bound_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.ReductionTheorem.reduction_bound_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.ReductionTheorem.reduction_uses_one' depends on axioms: [propext, Quot.sound]
'KCounter.ReductionTheorem.reduction_uses_two' depends on axioms: [propext, Quot.sound]
'KCounter.ReductionTheorem.reduction_admissibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.Bridge.unifiable_iff_kunif' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.Bridge.onlyP_inputOne' depends on axioms: [propext, Quot.sound]
'KCounter.Bridge.reach_iff_kunif_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.Bridge.reach_iff_kunif_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.Bridge.sourceReach_iff_kunif_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.Bridge.sourceReach_iff_kunif_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.Computability.computable_gnum_inputOne_compile' depends on axioms: [propext, Classical.choice, Quot.sound]
'KCounter.kUnification_undecidable_of_twoCounter' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 1112 declarations of the modules KCounter.*; declarations with other axioms: 0 []
```

`lake env lean --run scripts/ReplayKCounter.lean` replays in the kernel the 1540 constants of the modules
`KCounter.*` (1112) and of the five `KUnif` modules they import (428), on top of an environment
that contains only the Mathlib modules imported by these modules; all are accepted.

The sources of `KCounter` contain no `sorry`, `admit`, `axiom` declaration, `native_decide`,
`implemented_by`, `extern`, `unsafe` or `debug.*` option.

## Third proof: two-counter machines, two variables

The library `KMargins` (folder `KMargins/`, root `KMargins.lean`, a second `[[lean_lib]]` in
`lakefile.toml`) is a third, independent
formalization: a reduction of the halting problem for deterministic two-counter machines started
at the counters `(0, 0)` to unification in `K` for formulas in two variables. It is the download
`unification_jarebek_hostile_audit.zip` (written for Lean 4.19 by AI models in an environment
without Lean), with the namespace `KUnification` renamed to `KMargins`, compiled and checked here
with Lean 4.36.0 and Mathlib v4.36.0, together with four new files: the bridge to `KUnif`, the coding of machines,
the computability of the reduction, and the external theorem.

### What is proved

The download's language: `Formula I V` has the box indices `I` and the variables `V`;
`Formula.Valid A` is truth at every world of every frame `W : Type` (the empty type included) under
every valuation; `Formula.Unifiable A` is `∃ s : V → Formula I V, Valid (subst s A)`;
`Mono = Formula Unit Bool`, with the two variables `p = atom false` and `z = atom true`.
`Machine` is a deterministic two-counter machine (states `0, …, n`, a start and a halting state,
instructions `inc1`, `inc2`, `dec1`, `dec2`, `jump`; a state without instruction jumps to the
halting state), `M.Halts` says that the halting state occurs in the run from `(0, 0)`, and
`reduction M : Mono` is the reduction instance. As printed by Lean (`CheckKMargins.lean`):

```lean
-- KMargins/Main.lean: the download's results, no hypotheses
halts_iff_K_unifiable : ∀ (M : Machine), M.Halts ↔ Formula.Unifiable (reduction M)
halts_iff_ground_unifier : ∀ (M : Machine),
  M.Halts ↔ ∃ s, (∀ (b : Bool), Formula.Ground (s b)) ∧ (Formula.subst s (reduction M)).Valid
@nonhalting_no_substitution : ∀ {V : Type} (M : Machine),
  ¬M.Halts → ∀ (s : Bool → Formula Unit V), ¬(Formula.subst s (reduction M)).Valid
@unifiable_alphabet_iff : ∀ {I V V' : Type} (A : Formula I V), A.Unifiable ↔ ∃ s, (Formula.subst s A).Valid
passive_reduction : ∀ (M : Machine), PassiveAdmissible (reduction M) ↔ ¬M.Halts

-- KMargins/Bridge.lean: translation `toKUnif : Mono → KUnif.Formula` (p ↦ var 0, z ↦ var 1)
valid_iff_mem_K : ∀ (A : Mono), Formula.Valid A ↔ toKUnif A ∈ KUnif.K
vars_toKUnif : ∀ (A : Mono), ∀ n ∈ (toKUnif A).vars, n ≤ 1
unifiable_iff_kUnif_unifiable : ∀ (A : Mono), Formula.Unifiable A ↔ KUnif.Unifiable (toKUnif A)
halts_iff_kUnif_unifiable : ∀ (M : Machine), M.Halts ↔ KUnif.Unifiable (toKUnif (reduction M))

-- KMargins/Computability.lean
computable_gnum_reduction : Computable fun M => KUnif.gnum (toKUnif (reduction M))

-- KMargins/External.lean: conditional on the external theorem
def KMargins.TwoCounterHaltingUndecidable : Prop :=
¬ComputablePred fun M => M.Halts
kUnification_undecidable_of_twoCounterHalting : TwoCounterHaltingUndecidable → KUnif.MainTheoremAllFormulas
```

The bridge handles the three differences between the languages: the download's substitutions
take values in `Formula Unit Bool`, those of `KUnif` in formulas over `p₀, p₁, …` (the backward
direction goes through `unifiable_alphabet_iff` with the alphabet `ℕ` and a translation
`ofKUnif : KUnif.Formula → Formula Unit ℕ`); the download's validity allows the empty frame,
`KUnif.K` requires a non-empty one (a formula is true at a world `x : W` only if `W` is non-empty);
the download's formulas are indexed by the types `I = Unit` and `V = Bool`. `neg A` goes to
`A → ⊥`.

### The external theorem

**`kUnification_undecidable_of_twoCounterHalting` depends on an external theorem.**
`TwoCounterHaltingUndecidable` (`KMargins/External.lean:41`) is the undecidability of the halting
problem for deterministic two-counter machines started at `(0, 0)`: M. L. Minsky, *Computation:
Finite and Infinite Machines*, Prentice-Hall 1967, sections 11 and 14 (two-counter machines are
universal, an input being produced by an initialization program); see also A. Dudenhefner,
*Certified Decision Procedures for Two-Counter Machines*, FSCD 2022, LIPIcs 228, Definition 2 and
Theorem 6, whose Coq Library of Undecidability Proofs mechanizes the classical result. It is not
proved in Lean and it is not an `axiom`: it is a definition of a proposition, used only as the
hypothesis of `kUnification_undecidable_of_twoCounterHalting`, so it does not show up in the
axiom reports. Machines are coded by natural numbers through the bijection `machineEquiv` with the
raw forms `(n, start, halt, codes)` in `ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)` that satisfy the primitive
recursive condition `RawMachine.Ok` (`KMargins/Coding.lean`). The unconditional undecidability of
unification in `K` is `KUnif.mainTheoremAllFormulas` above; this route gives it again from
Minsky's theorem.

### Files

| File | Lines | Content |
|---|---:|---|
| `KMargins/Syntax.lean` | 212 | formulas, substitution, groundness, truth (download) |
| `KMargins/BoundedPaths.lean` | 163 | paths, maximal path lengths, parity (download) |
| `KMargins/TwoBit.lean` | 130 | two-bit disagreement lemma (download) |
| `KMargins/Machine.lean` | 228 | two-counter machines, runs, `Halts` (download) |
| `KMargins/Modal.lean` | 268 | roles, sorts, numerical tests, return guard (download) |
| `KMargins/Bits.lean` | 191 | modal definition of the two bits (download) |
| `KMargins/ReductionSyntax.lean` | 66 | the input formula `input M` (download) |
| `KMargins/Stages.lean` | 208 | stage partition, selectors, ground witnesses (download) |
| `KMargins/Positive.lean` | 175 | `Valid`, `Unifiable`, halting machines give unifiers (download) |
| `KMargins/Negative.lean` | 318 | countermodel for non-halting machines (download) |
| `KMargins/Compiler.lean` | 263 | from four boxes to one box: `translate`, `compile` (download) |
| `KMargins/Main.lean` | 140 | `reduction`, the main results (download) |
| `KMargins/Bridge.lean` | 177 | `toKUnif`, the bridge to `KUnif` (new) |
| `KMargins/Coding.lean` | 153 | `Primcodable Machine` (new) |
| `KMargins/Computability.lean` | 221 | `M ↦ gnum (toKUnif (reduction M))` is primitive recursive (new) |
| `KMargins/External.lean` | 63 | `TwoCounterHaltingUndecidable`, the conditional theorem (new) |
| `KMargins.lean` | 40 | imports all modules; marks the external dependence |
| `CheckKMargins.lean` | 98 | statements, axioms, check of all `KMargins.*` declarations |
| `KMarginsChecks.lean` | 577 | the download's check files, ported (not part of the library) |
| `scripts/ReplayKMargins.lean` | 65 | kernel replay of all `KMargins` constants |

`KMargins` uses the Lean module system like `KUnif`; it imports only Lean core, Mathlib
(`Mathlib.Computability.Primrec.List`), its own modules and `KUnif.Basic`, `KUnif.Numbering`. No
`KUnif/*.lean` file and not `Check.lean` was changed.

### Changes versus the download

No definition was changed, and no statement of a main result (nor of any other theorem of the
twelve modules). The complete list of changes:

1. The namespace `KUnification` is renamed `KMargins`, the modules `KUnification.*` are
   `KMargins.*`.
2. Every file starts with `module`, its imports are `public import`, and its content is in
   `@[expose] public section` (with this toolchain a non-module file that imports Mathlib gets a
   warning). `Syntax.lean` no longer imports `Lean`, which it did not use.
3. Proofs only: the deprecated lemma names `if_pos`, `if_neg`, `dif_pos` are replaced by
   `ite_eq_left`, `ite_eq_right`, `dite_eq_left` (same statements; `Bits.lean`,
   `ReductionSyntax.lean`, `Stages.lean`), and in `Modal.lean` the proof term of `ground_sort` is
   `ground_uniformHeight Role.s n` instead of `ground_uniformHeight .s n`, whose `.s` Lean could
   not resolve.

Otherwise the twelve modules are the download's text. All the download's check files elaborate
and are in `KMarginsChecks.lean` (`StatementChecks`, `DefinitionChecks`, `Alignment`,
`HostileChecks`, `Audit`, `Smoke` with its two `#eval` lines, which print the sizes 7530 and
11444 of `reduction immediateHalt` and `reduction loopMachine`); none was dropped. The download's
interfaces `halts_iff_provable_instance`, `pullback_decider` and `undecidability_transfer` are kept
as they are.

### Checks and axioms

```
lake build
lake env lean CheckKMargins.lean
lake env lean KMarginsChecks.lean
lake env lean --run scripts/ReplayKMargins.lean
```

The build has no errors and no warnings. Output of `CheckKMargins.lean`:

```
'KMargins.halts_iff_K_unifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMargins.halts_iff_ground_unifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMargins.nonhalting_no_substitution' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMargins.unifiable_alphabet_iff' depends on axioms: [propext, Quot.sound]
'KMargins.passive_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMargins.unifiable_iff_kUnif_unifiable' depends on axioms: [propext, Quot.sound]
'KMargins.halts_iff_kUnif_unifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMargins.computable_gnum_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KMargins.kUnification_undecidable_of_twoCounterHalting' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 1021 declarations of the modules KMargins.*; declarations with other axioms: 0 []
```

Kernel replay (`scripts/ReplayKMargins.lean`, adapted from
`scripts/ReplayKUnif.lean`): the 1021 constants of the modules `KMargins.*` (556
theorems, all with their proofs, 412 definitions, no axiom) are re-checked by the kernel on top of
an environment with only `Mathlib.Computability.Primrec.List`, `KUnif.Basic` and
`KUnif.Numbering`:

```
modules in the KMargins environment: 2541; unexpected (not KMargins/KUnif/Mathlib/core/Lake/deps): #[]
KMargins constants to replay: 1021
theorems: 556, definitions: 412, axioms: 0, other (inductives, constructors, recursors, opaques, quotients): 53
KMargins.halts_iff_K_unifiable in replayed env: true
KMargins.halts_iff_kUnif_unifiable in replayed env: true
KMargins.kUnification_undecidable_of_twoCounterHalting in replayed env: true
replay finished
```

The `KMargins` sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
`extern`, `unsafe` or `debug.*` option.

## Fourth proof: the domino problem

The library `KDomino` (folder `KDomino/`, root `KDomino.lean`, a second `[[lean_lib]]` in
`lakefile.toml`) is a fourth, independent formalization: a reduction of the domino problem
(tilings of the quadrant `ℕ × ℕ`, no seed tile) to unification in `K` for formulas in the single
variable `p₀`. Its first version, the download `unification_domino`, was written by AI models for
Lean 4.36 and Mathlib v4.36 in an environment without Lean. We compiled it with Lean, repaired and
checked it, with the namespace `KUnif.Domino` renamed to `KDomino`, on top of the unchanged
modules of `KUnif`, together with one new file
for the external theorem. The download already states everything with the definitions
`KUnif.Formula`, `KUnif.K`, `KUnif.Unifiable`, `KUnif.OnlyP` and `KUnif.gnum`, so no bridge is
needed.

**This fourth proof relies on an external theorem, the undecidability of the domino problem
(Berger 1966), which is stated in KDomino/External.lean as the hypothesis DominoUndecidable and
not proved in this repository.**

### Building

```
lake build KDomino
lake env lean CheckKDomino.lean          # statements, axioms, check of all KDomino.* declarations
lake env lean KDominoChecks.lean         # the download's Check.lean
lake env lean KDominoSeeded.lean         # the download's SeededCorrespondence.lean
lake env lean --run scripts/ReplayKDomino.lean   # kernel replay
```

### What is proved

A tile set `D : Tileset n` has the tiles `Fin n` and two Boolean relations `D.horizontal` and
`D.vertical`; `D.Tileable` says that some `f : ℕ → ℕ → Fin n` has
`D.horizontal (f i j) (f (i + 1) j) = true` and `D.vertical (f i j) (f i (j + 1)) = true` for all
`i`, `j`. The formula `psiRaw D` is `⊤` if `n = 0`, and otherwise
`(gammaF (hubTag n) 3 p₀ ∧ B D p₀) → ⊥`. Here `hubTag n` and `tileTag n` are ground formulas that
mark the hub worlds and the tile worlds, built from the formulas `β_j` of `KUnif/Defs.lean`;
`gammaF` is the agreement formula of `KUnif/Defs.lean` (for `d = 3`, paths of length 1 to 8 that
end at a hub world); with `[T]a = □(T → a)` and `⟨T⟩a = ◇(T ∧ a)` for `T = tileTag n`,
`B D a = ⟨T⟩⊤ ∧ [T](L ∧ (⟨T⟩[T]a → [T]⟨T⟩a)) ∧ ([T]a → [T][T]a)`, where the ground formula
`L = localF D` says that a tile world of phase `i` (one of three phases, coded by two bits) sees
tile worlds of the phases `i + 1` and `i + 2`, and that a tile world with label `t` (a tile number
coded in binary) sees only tile worlds of phase `i + 1` with a label allowed to the right of `t`
or of phase `i + 2` with a label allowed above `t`. As printed by Lean (`CheckKDomino.lean`):

```lean
-- KDomino/Positive.lean: no hypotheses
domino_reduction_one_variable : ∀ {n : ℕ} (D : Tileset n),
  KUnif.OnlyP (psiRaw D) ∧ (¬D.Tileable ↔ KUnif.Unifiable (psiRaw D))

-- KDomino/ComputabilityInterface.lean, KDomino/Compiler.lean: coding and computability
@[reducible] def KDomino.TilesetCode : Type := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
def KDomino.decodeTileset : (c : TilesetCode) → Tileset c.1 :=
fun c => { horizontal := fun t u => decide ((↑t, ↑u) ∈ c.2.1), vertical := fun t u => decide ((↑t, ↑u) ∈ c.2.2) }
def KDomino.reductionCode : TilesetCode → ℕ := fun c => KUnif.gnum (psiRaw (decodeTileset c))
code_domino : ∀ (c : TilesetCode), KUnif.code (psiRaw (decodeTileset c)) = cDomino c
computable_reductionCode : Computable reductionCode

-- KDomino/External.lean: conditional on the external theorem
def KDomino.DominoUndecidable : Prop := ¬ComputablePred fun c => (decodeTileset c).Tileable
main_of_dominoUndecidable : DominoUndecidable → KUnif.MainTheorem
mainAllFormulas_of_dominoUndecidable : DominoUndecidable → KUnif.MainTheoremAllFormulas
mainPromise_of_dominoUndecidable : DominoUndecidable → KUnif.MainTheoremPromise
```

The unifiers are arbitrary substitutions `ℕ → KUnif.Formula` (the proof constructs a ground one).
If `D` tiles the quadrant, the tiling gives one model (the grid, a hub world seeing every grid
point, a chain of marker worlds for the bits) in which every substitution instance of
`psiRaw D` is false at the hub (`Negative.lean`, `Assembly.lean`). If `D` does not tile the
quadrant, a canonical model of complete theories of ground formulas (`Canonical.lean`) and the
construction of a tiling from three-phase graphs (`Geometry.lean`, `Extraction.lean`) give
finitely many ground instances `B D θ₁, …, B D θₘ` that are not satisfiable together, and the
compression lemma `KUnif.compression` turns them into a ground unifier (`Positive.lean`,
`Assembly.lean`). The map `cDomino` computes the code of `psiRaw (decodeTileset c)` with lists
and arithmetic only; `code_domino` is an equality of lists of numbers, and `cDomino` is primitive
recursive. `CheckKDomino.lean` also checks, by `example`s, that these statements are about the
definitions of `KUnif/Statement.lean`.

### The external theorem

**`main_of_dominoUndecidable`, `mainAllFormulas_of_dominoUndecidable` and
`mainPromise_of_dominoUndecidable` depend on an external theorem.** `DominoUndecidable`
(`KDomino/External.lean:49`) is the undecidability of the domino problem: R. Berger, *The
undecidability of the domino problem*, Memoirs of the AMS 66, 1966; R. M. Robinson,
*Undecidability and nonperiodicity for tilings of the plane*, Inventiones Mathematicae 12, 1971.
It is formalized in Lean in the project LeanWang (https://github.com/edemaine/lean-wang, Lean
4.35, Mathlib v4.35), which is not imported here. LeanWang proves `¬ ComputablePred TilesPlane`
for lists of Wang tiles; the download's `WangBridge.lean` codes a list of Wang tiles as a
`TilesetCode` by a computable map and proves that the list tiles the plane iff its code tiles the
quadrant (one direction by restriction, the other by LeanWang's finite-square compactness
theorem), so LeanWang's theorem gives `DominoUndecidable`. `WangBridge.lean` imports LeanWang and
cannot be built here: an unchanged copy is kept, not built, in `optional/WangBridge.lean`.

`DominoUndecidable` is not proved in this repository and it is not an `axiom`: it is a definition
of a proposition, used only as the hypothesis of the three theorems, so it does not show up in the
axiom reports. Their proofs use `nonTileable_undecidable` (the complement of the domino problem
is undecidable too), the many-one reduction `nonTileable_iff_reductionCode` (from
`domino_reduction_one_variable` and `KUnif.gnum_injective`) and `computable_reductionCode`. The
unconditional undecidability of unification in `K` is `KUnif.mainTheorem` (with
`KUnif.mainTheoremAllFormulas`, `KUnif.mainTheoremPromise`); this route gives it again from
Berger's theorem.

### Files

| File | Lines | Content |
|---|---:|---|
| `KDomino/Defs.lean` | 128 | `Tileset`, `Tileable`, the formulas, `psiRaw` (download) |
| `KDomino/Geometry.lean` | 134 | three-phase graphs, a tiling from a phase graph (download) |
| `KDomino/Semantics.lean` | 233 | ground tags, guarded boxes and diamonds, depth of `B` (download) |
| `KDomino/Markers.lean` | 136 | the chain of marker worlds (download) |
| `KDomino/Extraction.lean` | 191 | truth of `localF`, a tiling from ground tests (download) |
| `KDomino/Labels.lean` | 129 | binary labels of the tiles (download) |
| `KDomino/Canonical.lean` | 482 | complete ground theories, canonical model, truth lemma (download) |
| `KDomino/Assembly.lean` | 143 | `psiRaw` has one variable, the two directions assembled (download) |
| `KDomino/Negative.lean` | 291 | the model of a tiling refutes every instance (download) |
| `KDomino/Positive.lean` | 110 | finite obstruction, `domino_reduction_one_variable` (download) |
| `KDomino/ComputabilityInterface.lean` | 73 | `TilesetCode`, `decodeTileset`, `reductionCode` (download) |
| `KDomino/Compiler.lean` | 383 | `cDomino`, `code_domino`, `computable_reductionCode` (download) |
| `KDomino/External.lean` | 110 | `DominoUndecidable`, the conditional theorems (new) |
| `KDomino.lean` | 42 | imports all modules; marks the external dependence |
| `CheckKDomino.lean` | 119 | statements, axioms, check of all `KDomino.*` declarations |
| `KDominoChecks.lean` | 95 | the download's `Check.lean`, ported (not part of the library) |
| `KDominoSeeded.lean` | 30 | the download's `SeededCorrespondence.lean`, ported (not part of the library) |
| `scripts/ReplayKDomino.lean` | 82 | kernel replay of all `KDomino` constants |
| `optional/WangBridge.lean` | 190 | the download's bridge to LeanWang, unchanged, not built |

`KDomino` uses the Lean module system like `KUnif`; it imports only Lean core, Mathlib
(`Mathlib.Tactic.FinCases`, `Mathlib.Data.Nat.Bitwise`, `Mathlib.Computability.Primrec.List`,
`Mathlib.Data.Nat.Find`), its own modules and `KUnif.Semantics`, `KUnif.Computability`,
`KUnif.Compression`. No `KUnif/*.lean` file, not `KUnif.lean` and not `Check.lean` was changed.
The download's own copies of the `KUnif` modules are not used: they differ from ours only by
deleted declarations and by the imports `Mathlib.Tactic` and `Mathlib.Computability.Primrec.List`,
and the `KDomino` modules need no definition that exists only in them.

### Changes versus the download

No definition was changed, and no statement of a main result (nor of any other theorem of the
twelve modules). The complete list of changes:

1. The namespace `KUnif.Domino` is renamed `KDomino`, the modules `KUnif.Domino.*` are
   `KDomino.*`; `open Formula` became `open KUnif KUnif.Formula` (in `Compiler.lean`,
   `open KUnif KUnif.Formula KUnif.Code`).
2. Repaired proofs: `Markers.main_not_beta` (the implicit `m` is given, so that `omega` sees
   the bound), `Labels.bitNumber_lt` (the zero case `by decide`, which fails on a goal with a free
   variable, became `by simp [bitNumber]`), `Canonical.mem_and` (the formula `and a b` is given
   where `_` was left to unification), `Compiler.code_phaseF` (`split <;> try split <;> simp …`
   left the first case open; the two cases are now separate), `Compiler.code_allowedD`
   (`simp [… code]` was ambiguous, since `code` also names a function of Lean's documentation
   system; now `KUnif.code`).
3. Deprecations and linters: `if_pos`, `if_neg`, `dif_pos` are replaced by `ite_eq_left`,
   `ite_eq_right`, `dite_eq_left` (same statements; `Canonical.lean`, `Assembly.lean`,
   `Negative.lean`, `Compiler.lean`), `push_neg` by `push Not` (twice in `Canonical.lean`),
   `try rfl` by `rfl` (three times in `Compiler.lean`); unused simp arguments are removed
   (`Labels.bitNumber_testBit`, where `cases hb : b k` became `cases b k`, and
   `Negative.c_tile`, whose unused `have h₂` is removed), as is an unreachable `<;> decide` in
   `Negative.grid_phase_true`; the unused binder `a` in `Compiler.prTestBit` became `_`.
4. `WangBridge.lean` is not in the library (it imports LeanWang). Its endpoints
   `main_via_domino`, `main_all_via_domino`, `main_promise_via_domino` correspond to the three
   conditional theorems of `External.lean`, its `quadrant_domino_hardness` to
   `nonTileable_undecidable`; its `fixedHalting_manyOneReducible_unification` (a many-one
   reduction from the halting problem, through LeanWang's reduction) has no counterpart here.
5. The check files: `KDominoChecks.lean` is the download's `Check.lean` with the import
   `KDomino`, `open … KDomino`, `#print KUnif.code` instead of `#print code` (which also prints the
   function of Lean's documentation system) and the axiom audit run over the modules `KUnif.*` and
   `KDomino.*`; `KDominoSeeded.lean` is `SeededCorrespondence.lean` with the import `KDomino`,
   `open KUnif KDomino`, and without the options `maxRecDepth 100000` and `maxHeartbeats 0`, which
   are not needed. Both elaborate; nothing was dropped. The six seeded fixtures pass (alphabets of
   0, 1, 2, 3, 5 and 7 tiles, codes of 1, 4650, 7829, 13774, 29685 and 38199 symbols).
6. New files: `External.lean`, `KDomino.lean`, `CheckKDomino.lean`,
   `scripts/ReplayKDomino.lean`.

Otherwise the twelve modules are the download's text, including docstrings that still describe
the proofs as not yet compiled. The download's Markdown, text, JSON, shell and Python files are
not copied.

### Checks and axioms

The build has no errors and no warnings. Output of `CheckKDomino.lean`:

```
'KDomino.domino_reduction_one_variable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KDomino.not_tileable_iff_unifiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KDomino.onlyP_psiRaw' depends on axioms: [propext, Quot.sound]
'KDomino.code_domino' depends on axioms: [propext, Quot.sound]
'KDomino.computable_reductionCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'KDomino.nonTileable_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KDomino.main_of_dominoUndecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KDomino.mainAllFormulas_of_dominoUndecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'KDomino.mainPromise_of_dominoUndecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 563 declarations of the modules KDomino.*; declarations with other axioms: 0 []
```

`KDominoChecks.lean` ends with `Checked 1353 local declarations: standard axioms only.` (the
modules `KUnif.*` and `KDomino.*` of its environment).

Kernel replay (`scripts/ReplayKDomino.lean`, adapted from `scripts/ReplayKUnif.lean`): the 1353
constants of the modules `KDomino.*` (563: 366 theorems, all with their proofs, 185 definitions)
and of the ten `KUnif` modules they import (790) are re-checked by the kernel on top of an
environment with only the Mathlib modules these modules import:

```
modules in the KDomino environment: 2547; unexpected (not KDomino/KUnif/Mathlib/core/Lake/deps): #[]
KUnif modules imported by KDomino: #[KUnif.Statement, KUnif.Basic, KUnif.Presentation, KUnif.Defs, KUnif.Semantics, KUnif.Computability, KUnif.Locality, KUnif.QuasiKernel, KUnif.Equations, KUnif.Compression]
constants to replay: 1353 (KDomino: 563, of which 366 theorems and 185 definitions; KUnif: 790)
theorems: 888, definitions: 444, axioms: 0, other (inductives, constructors, recursors, opaques, quotients): 21
KDomino/KUnif modules in the base environment: 0
KDomino.domino_reduction_one_variable present in base env before replay: false
KDomino.computable_reductionCode present in base env before replay: false
KDomino.main_of_dominoUndecidable present in base env before replay: false
KDomino.mainAllFormulas_of_dominoUndecidable present in base env before replay: false
KDomino.mainPromise_of_dominoUndecidable present in base env before replay: false
KDomino.domino_reduction_one_variable in replayed env: true
KDomino.computable_reductionCode in replayed env: true
KDomino.main_of_dominoUndecidable in replayed env: true
KDomino.mainAllFormulas_of_dominoUndecidable in replayed env: true
KDomino.mainPromise_of_dominoUndecidable in replayed env: true
replay finished
```

The sources of `KDomino` contain no `sorry`, `admit`, `axiom` declaration, `native_decide`,
`implemented_by`, `extern`, `unsafe`, `set_option` or `debug.*` option.
