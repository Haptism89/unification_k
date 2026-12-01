module

public import KDomino.Compiler

/-!
# The external theorem and the undecidability of unification in `K`

* `DominoUndecidable`: the undecidability of the (unseeded) domino problem, for the tile sets
  coded by `TilesetCode` and decoded by `decodeTileset` (`KDomino/ComputabilityInterface.lean`).
  **This is an external theorem: it is stated here as a proposition and NOT proved in this
  repository.** It is not an `axiom`; it enters only as the hypothesis of the three theorems below.
* `main_of_dominoUndecidable`, `mainAllFormulas_of_dominoUndecidable`,
  `mainPromise_of_dominoUndecidable`: if the external theorem holds, then `KUnif.MainTheorem`,
  `KUnif.MainTheoremAllFormulas` and `KUnif.MainTheoremPromise` hold. The proofs use the reduction
  `domino_reduction_one_variable`, the computability of the reduction map
  `computable_reductionCode` and the injectivity `KUnif.gnum_injective` of the Gödel numbering.

These are the conditional endpoints of the download's `WangBridge.lean` (kept, not built, in
`optional/WangBridge.lean`), where the hypothesis is discharged by the Lean project LeanWang.
-/

@[expose] public section

namespace KDomino

open KUnif

/-- **External theorem, not proved in this repository.** The domino problem is undecidable: there
is no algorithm that decides, for a finite set of tiles with given horizontal and vertical
adjacency relations, whether it tiles the quadrant `ℕ × ℕ` (`Tileset.Tileable`, no seed tile).
Tile sets are coded by `TilesetCode = ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)` (the number of tiles and
the lists of allowed horizontal and vertical pairs, decoded by `decodeTileset`), with Mathlib's
`Primcodable` structure on products and lists.

This is the classical theorem of R. Berger, *The undecidability of the domino problem*, Memoirs of
the AMS 66, 1966; see also R. M. Robinson, *Undecidability and nonperiodicity for tilings of the
plane*, Inventiones Mathematicae 12, 1971. It is formalized in Lean in the project LeanWang
(https://github.com/edemaine/lean-wang, Lean 4.35, Mathlib v4.35), which is not imported here.

LeanWang proves `¬ ComputablePred TilesPlane` for finite lists of Wang tiles (tiling of the plane
`ℤ × ℤ`, edge colours matching). The download's `WangBridge.lean` turns a list of Wang tiles into
a `TilesetCode` by a computable map (tiles are list indices, the allowed pairs are the matching
ones) and proves that the list tiles the plane iff its code tiles the quadrant (restriction one
way, LeanWang's finite-square compactness theorem the other way); so a decision procedure for this
proposition's predicate would decide `TilesPlane`, and LeanWang's theorem gives exactly this
proposition.

It is a proposition, not an axiom: it is used only as a hypothesis. -/
def DominoUndecidable : Prop :=
  ¬ ComputablePred fun c : TilesetCode => (decodeTileset c).Tileable

/-- The complement of the domino problem is undecidable too (the form of the hypothesis of the
download's `undecidable_from_domino_hardness`; in `WangBridge.lean` this is
`quadrant_domino_hardness`). Conditional on the external theorem `DominoUndecidable`. -/
theorem nonTileable_undecidable (h : DominoUndecidable) :
    ¬ ComputablePred fun c : TilesetCode => ¬ codeTileable c :=
  fun hc => h (hc.not.of_eq fun _ => not_not)

/-- The reduction map `reductionCode c = gnum (psiRaw (decodeTileset c))` sends the tile sets that
do not tile the quadrant exactly to the Gödel numbers of unifiable formulas in `p₀`. -/
theorem nonTileable_iff_reductionCode (c : TilesetCode) :
    (¬ codeTileable c) ↔ ∃ φ : Formula, gnum φ = reductionCode c ∧ OnlyP φ ∧ Unifiable φ := by
  obtain ⟨hp, hiff⟩ := domino_reduction_one_variable (decodeTileset c)
  constructor
  · intro h
    exact ⟨psiRaw (decodeTileset c), rfl, hp, hiff.1 h⟩
  · rintro ⟨φ, hφ, -, hu⟩
    have he : φ = psiRaw (decodeTileset c) := gnum_injective hφ
    rw [he] at hu
    exact hiff.2 hu

/-- **Unification in `K` for formulas in `p₀` is undecidable, conditionally on the external
theorem `DominoUndecidable`** (Berger's theorem, not proved in this repository). -/
theorem main_of_dominoUndecidable (h : DominoUndecidable) : MainTheorem := by
  intro hdec
  apply nonTileable_undecidable h
  exact ComputablePred.computable_of_manyOneReducible
    ⟨reductionCode, computable_reductionCode, nonTileable_iff_reductionCode⟩ hdec

/-- **Unification in `K` is undecidable, conditionally on the external theorem
`DominoUndecidable`** (Berger's theorem, not proved in this repository). -/
theorem mainAllFormulas_of_dominoUndecidable (h : DominoUndecidable) :
    MainTheoremAllFormulas := by
  intro hdec
  apply nonTileable_undecidable h
  refine ComputablePred.computable_of_manyOneReducible
    ⟨reductionCode, computable_reductionCode, fun c => ?_⟩ hdec
  show (¬ codeTileable c) ↔ ∃ φ : Formula, gnum φ = reductionCode c ∧ Unifiable φ
  rw [nonTileable_iff_reductionCode]
  constructor
  · rintro ⟨φ, hφ, -, hu⟩
    exact ⟨φ, hφ, hu⟩
  · rintro ⟨φ, hφ, hu⟩
    have he : φ = psiRaw (decodeTileset c) := gnum_injective hφ
    exact ⟨φ, hφ, he ▸ (domino_reduction_one_variable (decodeTileset c)).1, hu⟩

/-- **No computable function decides unifiability on the Gödel numbers of formulas in `p₀`,
conditionally on the external theorem `DominoUndecidable`** (Berger's theorem, not proved in this
repository). -/
theorem mainPromise_of_dominoUndecidable (h : DominoUndecidable) : MainTheoremPromise := by
  rintro ⟨f, hf, hcorr⟩
  apply nonTileable_undecidable h
  refine ComputablePred.computable_iff.2
    ⟨fun c => f (reductionCode c), hf.comp computable_reductionCode, ?_⟩
  funext c
  apply propext
  obtain ⟨hp, hiff⟩ := domino_reduction_one_variable (decodeTileset c)
  exact hiff.trans (hcorr _ hp).symm

end KDomino
