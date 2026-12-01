# Unification for modal logic K is undecidable: standalone Lean formalization

A Lean 4 formalization of the paper *Unification for modal logic K is undecidable*
(`note_2026-12-01.pdf`, the version of 1 December 2026). It imports nothing but Mathlib, states the main theorem as the paper does, and uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Use of AI

This formalization is AI-driven. Like the proof in the note, it was produced by AI models (ChatGPT
and Claude) in an intensive collaboration guided by the author, see the section *Use of AI* of the
note. The extraction of this Mathlib-only version from an earlier formalization in a larger library,
and its independent check, were done by the author together with Claude.

## Building

- Toolchain: Lean 4.36.0, Mathlib v4.36.0 (`lean-toolchain`, `lake-manifest.json`).

To build and check, with `elan` installed:

```
cd unification_lean
lake exe cache get      # downloads the compiled Mathlib
lake build
lake env lean Check.lean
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
