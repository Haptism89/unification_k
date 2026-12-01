import KUnif.Domino.Compiler
import LeanWang.Final

/-! # Bridge to the public LeanWang plane-tiling undecidability theorem.
This optional file is intentionally not an import of the Mathlib-only core.
It requires the upstream LeanWang project (Apache 2.0), checked in a common
Lean/Mathlib toolchain with KUnif. No K-unification result is imported from it.
The representation conversion handles repeated tiles and the empty list.
-/

namespace KUnif.Domino

open LeanWang

/-- Enumerate pairs of valid indices, rather than identify equal tiles. -/
def indexPairs (n : ℕ) : PairList :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i,j)

theorem mem_indexPairs (n i j : ℕ) : (i,j) ∈ indexPairs n ↔ i < n ∧ j < n := by
  simp [indexPairs, List.mem_flatMap, List.mem_map, List.mem_range]

/-- Total lookup used in the executable conversion. Its default is never read
    for a valid tile index. -/
def wangAt (T : TileSet) (i : ℕ) : WangTile := T.getD i ⟨0,0,0,0⟩

theorem wangAt_eq (T : TileSet) (i : ℕ) (hi : i < T.length) : wangAt T i = T[i] := by
  simp [wangAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hi]

theorem wangAt_mem (T : TileSet) (i : Fin T.length) : wangAt T i.val ∈ T := by
  rw [wangAt_eq T i.val i.isLt]
  exact List.mem_of_getElem (l := T) (i := i.val) rfl

theorem exists_wangIndex (T : TileSet) (a : WangTile) (ha : a ∈ T) :
    ∃ i : Fin T.length, wangAt T i.val = a := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.1 ha
  exact ⟨⟨i,hi⟩,(wangAt_eq T i hi).trans he⟩

def wangHPairs (T : TileSet) : PairList :=
  (indexPairs T.length).filter fun p => decide ((wangAt T p.1).HMatches (wangAt T p.2))

def wangVPairs (T : TileSet) : PairList :=
  (indexPairs T.length).filter fun p => decide ((wangAt T p.1).VMatches (wangAt T p.2))

def wangCode (T : TileSet) : TilesetCode := (T.length, wangHPairs T, wangVPairs T)

theorem wang_horizontal (T : TileSet) (i j : Fin T.length) :
    (decodeTileset (wangCode T)).horizontal i j = true ↔
      (wangAt T i.val).HMatches (wangAt T j.val) := by
  simp [wangCode, decodeTileset, wangHPairs, mem_indexPairs, i.isLt, j.isLt]

theorem wang_vertical (T : TileSet) (i j : Fin T.length) :
    (decodeTileset (wangCode T)).vertical i j = true ↔
      (wangAt T i.val).VMatches (wangAt T j.val) := by
  simp [wangCode, decodeTileset, wangVPairs, mem_indexPairs, i.isLt, j.isLt]

/-! ## Computability of the conversion -/

theorem indexPairs_primrec : Primrec indexPairs :=
  Primrec.list_flatMap Primrec.list_range
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem wangAt_primrec {α : Type*} [Primcodable α] {f : α → TileSet} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => wangAt (f a) (g a) :=
  (Primrec.list_getD (⟨0,0,0,0⟩ : WangTile)).comp hf hg

theorem wangHPairs_primrec : Primrec wangHPairs := by
  have hp : PrimrecRel fun (p : ℕ × ℕ) (T : TileSet) =>
      (wangAt T p.1).HMatches (wangAt T p.2) :=
    (Primrec.eq.comp
      (WangTile.e_primrec.comp (wangAt_primrec Primrec.snd (Primrec.fst.comp Primrec.fst)))
      (WangTile.w_primrec.comp (wangAt_primrec Primrec.snd (Primrec.snd.comp Primrec.fst)))).primrecRel
  exact hp.listFilter.comp (indexPairs_primrec.comp Primrec.list_length) Primrec.id

theorem wangVPairs_primrec : Primrec wangVPairs := by
  have hp : PrimrecRel fun (p : ℕ × ℕ) (T : TileSet) =>
      (wangAt T p.1).VMatches (wangAt T p.2) :=
    (Primrec.eq.comp
      (WangTile.n_primrec.comp (wangAt_primrec Primrec.snd (Primrec.fst.comp Primrec.fst)))
      (WangTile.s_primrec.comp (wangAt_primrec Primrec.snd (Primrec.snd.comp Primrec.fst)))).primrecRel
  exact hp.listFilter.comp (indexPairs_primrec.comp Primrec.list_length) Primrec.id

theorem wangCode_primrec : Primrec wangCode :=
  Primrec.pair Primrec.list_length (Primrec.pair wangHPairs_primrec wangVPairs_primrec)

theorem wangCode_computable : Computable wangCode := wangCode_primrec.to_comp

/-! ## Exact plane versus quadrant correspondence
Restriction is immediate. The reverse uses only the established finite-square
compactness theorem in LeanWang.Compactness (transitively imported by Final).
No seeded or periodic source problem is substituted for plane tilability.
-/

theorem plane_iff_codeTileable (T : TileSet) :
    LeanWang.TilesPlane T ↔ codeTileable (wangCode T) := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    let f : ℕ → ℕ → Fin T.length := fun i j =>
      Classical.choose (exists_wangIndex T (x ((i : ℤ),(j : ℤ))).val
        (x ((i : ℤ),(j : ℤ))).property)
    have he (i j : ℕ) : wangAt T (f i j).val = (x ((i : ℤ),(j : ℤ))).val :=
      Classical.choose_spec (exists_wangIndex T (x ((i : ℤ),(j : ℤ))).val
        (x ((i : ℤ),(j : ℤ))).property)
    refine ⟨f, ?_, ?_⟩
    · intro i j
      apply (wang_horizontal T (f i j) (f (i+1) j)).2
      rw [he i j, he (i+1) j]
      simpa using hx.1 ((i : ℤ),(j : ℤ))
    · intro i j
      apply (wang_vertical T (f i j) (f i (j+1))).2
      rw [he i j, he i (j+1)]
      simpa using hx.2 ((i : ℤ),(j : ℤ))
  · rintro ⟨f,h⟩
    apply (LeanWang.tilesPlane_iff_all_tileableSquares T).2
    intro k
    refine ⟨fun i j => wangAt T (f i.val j.val).val, ?_, ?_, ?_⟩
    · intro i j
      exact wangAt_mem T (f i.val j.val)
    · intro i j hi
      exact (wang_horizontal T (f i.val j.val) (f (i.val+1) j.val)).1 (h.1 i.val j.val)
    · intro i j hj
      exact (wang_vertical T (f i.val j.val) (f i.val (j.val+1))).1 (h.2 i.val j.val)

/-- The outstanding source-hardness premise, derived from the exact published
    plane tiling theorem after verifying the conversion. -/
theorem quadrant_domino_hardness : ¬ ComputablePred (fun c : TilesetCode => ¬ codeTileable c) := by
  intro h
  have hpos : ComputablePred codeTileable := h.not.of_eq fun _ => not_not
  have hplane : ComputablePred LeanWang.TilesPlane :=
    ComputablePred.computable_of_manyOneReducible
      ⟨wangCode, wangCode_computable, plane_iff_codeTileable⟩ hpos
  exact LeanWang.domino_problem_undecidable hplane

/-- Independent undecidability proof via Wang tiling. This is the same target
    proposition as in KUnif.Statement, with no change to formula syntax. -/
theorem main_via_domino : MainTheorem :=
  undecidable_from_domino_hardness quadrant_domino_hardness

theorem main_all_via_domino : MainTheoremAllFormulas :=
  undecidable_all_from_domino_hardness quadrant_domino_hardness

theorem main_promise_via_domino : MainTheoremPromise :=
  undecidable_promise_from_domino_hardness quadrant_domino_hardness

/-- A direct many-one reduction from the fixed-input halting problem, using
    the public Wang-tiling reduction certificate and the exact domino compiler. -/
theorem fixedHalting_manyOneReducible_unification :
    (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀
      (fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ OnlyP φ ∧ Unifiable φ) := by
  classical
  obtain ⟨f, hf, hc⟩ := LeanWang.fixedNonhalting_manyOneReducible_dominoProblem
  refine ⟨fun c => reductionCode (wangCode (f c)),
    computable_reductionCode.comp (wangCode_computable.comp hf), ?_⟩
  intro c
  rw [← code_reduction, ← plane_iff_codeTileable]
  have he := hc c
  change (¬ (Nat.Partrec.Code.eval c 0).Dom) ↔ LeanWang.TilesPlane (f c) at he
  tauto

end KUnif.Domino

#print axioms KUnif.Domino.quadrant_domino_hardness
#print axioms KUnif.Domino.main_via_domino
#print axioms KUnif.Domino.main_all_via_domino

#print axioms KUnif.Domino.main_promise_via_domino

#print axioms KUnif.Domino.fixedHalting_manyOneReducible_unification

/-! A successful run must check actual transitive axiom dependencies, not merely
    the text of the final proof. This command fails on any nonstandard axiom. -/
open Lean Elab Command

elab "#check_domino_endpoint_axioms" : command => do
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``KUnif.Domino.quadrant_domino_hardness,
    ``KUnif.Domino.main_via_domino,
    ``KUnif.Domino.main_all_via_domino,
    ``KUnif.Domino.main_promise_via_domino,
    ``KUnif.Domino.fixedHalting_manyOneReducible_unification]
  for c in targets do
    let axs ← liftCoreM <| Lean.collectAxioms c
    let other := axs.filter (fun a => !std.contains a)
    unless other.isEmpty do
      throwError m!"{c} uses nonstandard axioms: {other.toList}"
    logInfo m!"{c}: standard axioms only: {axs.toList}"

#check_domino_endpoint_axioms
