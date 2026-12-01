module

public import KDomino.ComputabilityInterface
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Find

/-! # Exact primitive-recursive compiler for the domino reduction.
The output is the original prefix code, not an alternative formula numbering.
Dependent Fin loops are replaced by ordinary bounded Nat loops only in the
compiler; the correspondence theorem checks the original syntax exactly.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula KUnif.Code

abbrev PairList := List (ℕ × ℕ)

/-- The disjunction compiler follows the parent's singleton convention. -/
def cBigOr : List (List ℕ) → List ℕ
  | [] => cBot
  | [a] => a
  | a :: b :: l => cOr a (cBigOr (b :: l))

theorem cBigOr_eq_rec : ∀ l : List (List ℕ),
    cBigOr l = List.recOn (motive := fun _ => List ℕ) l cBot
      (fun a l ih => List.casesOn (motive := fun _ => List ℕ) l a (fun _ _ => cOr a ih))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by rw [cBigOr, cBigOr_eq_rec (b :: l)]

theorem code_orD (a b : Formula) : code (or a b) = cOr (code a) (code b) := rfl

theorem code_bigOrD : ∀ l : List Formula, code (bigOr l) = cBigOr (l.map code)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by rw [bigOr, code_orD, code_bigOrD (b :: l)]; rfl

/-- Exact, ordered bounded enumeration, including the empty list. -/
theorem map_ofFn_range {α β : Type*} {n : ℕ} (f : Fin n → α) (g : α → β)
    (h : ℕ → β) (hh : ∀ i : Fin n, g (f i) = h i.val) :
    (List.ofFn f).map g = (List.range n).map h := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    exact hh ⟨i, by simpa using hi⟩

theorem code_all_nat {n : ℕ} (f : Fin n → Formula) (g : ℕ → List ℕ)
    (h : ∀ i : Fin n, code (f i) = g i.val) :
    code (allF f) = cBigAnd ((List.range n).map g) := by
  rw [allF, code_bigAnd, map_ofFn_range f code g h]

theorem code_some_nat {n : ℕ} (f : Fin n → Formula) (g : ℕ → List ℕ)
    (h : ∀ i : Fin n, code (f i) = g i.val) :
    code (someF f) = cBigOr ((List.range n).map g) := by
  rw [someF, code_bigOrD, map_ofFn_range f code g h]

/-! ## Code-only builders. No new modal syntax or semantics. -/

def cBit (j : ℕ) : List ℕ := cDia (cBeta j)
def cHigh (n : ℕ) : List ℕ := cDiaIt (markerDepth n + 1) cTop
def cPhaseB (n : ℕ) : List ℕ := cBit (bitWidth n)
def cPhaseC (n : ℕ) : List ℕ := cBit (bitWidth n + 1)
def cHub (n : ℕ) : List ℕ := cAnd (cHigh n) (cAnd (cPhaseB n) (cPhaseC n))
def cTile (n : ℕ) : List ℕ := cAnd (cHigh n) (cAnd (cNeg (cHub n)) (cDia (cHub n)))
def cPhase (n i : ℕ) : List ℕ :=
  if i = 0 then cAnd (cNeg (cPhaseB n)) (cNeg (cPhaseC n))
  else if i = 1 then cAnd (cPhaseB n) (cNeg (cPhaseC n))
  else cAnd (cNeg (cPhaseB n)) (cPhaseC n)
def cLiteral (c j : ℕ) : List ℕ := if c.testBit j then cBit j else cNeg (cBit j)
def cPattern (k c : ℕ) : List ℕ := cBigAnd ((List.range k).map (cLiteral c))
def cLabel (n t : ℕ) : List ℕ :=
  cBigOr (((List.range (2 ^ bitWidth n)).filter (fun c => decide (c % n = t))).map
    (cPattern (bitWidth n)))
def cGB (t a : List ℕ) : List ℕ := cBox (cImp t a)
def cGD (t a : List ℕ) : List ℕ := cDia (cAnd t a)
def cAllowed (n : ℕ) (p : PairList) (t : ℕ) : List ℕ :=
  cBigOr ((List.range n).map (fun u => if (t,u) ∈ p then cLabel n u else cBot))
def cSerial (n i : ℕ) : List ℕ := cImp (cPhase n i)
  (cAnd (cGD (cTile n) (cPhase n ((i+1)%3)))
        (cGD (cTile n) (cPhase n ((i+2)%3))))
def cEdge (c : TilesetCode) (i t : ℕ) : List ℕ :=
  cImp (cAnd (cPhase c.1 i) (cLabel c.1 t))
    (cGB (cTile c.1)
      (cOr (cAnd (cPhase c.1 ((i+1)%3)) (cAllowed c.1 c.2.1 t))
           (cAnd (cPhase c.1 ((i+2)%3)) (cAllowed c.1 c.2.2 t))))
def cEdges (c : TilesetCode) (i : ℕ) : List ℕ :=
  cBigAnd ((List.range c.1).map (cEdge c i))
def cLocal (c : TilesetCode) : List ℕ :=
  cAnd (cBigAnd ((List.range 3).map (cSerial c.1)))
       (cBigAnd ((List.range 3).map (cEdges c)))
def cCR (t a : List ℕ) : List ℕ := cImp (cGD t (cGB t a)) (cGB t (cGD t a))
def cCL (t a : List ℕ) : List ℕ := cImp (cGB t a) (cGB t (cGB t a))
def cBody (t l a : List ℕ) : List ℕ :=
  cAnd (cGD t cTop) (cAnd (cGB t (cAnd l (cCR t a))) (cCL t a))
def cDomino (c : TilesetCode) : List ℕ :=
  if c.1 = 0 then cTop else
    cImp (cAnd (cGamma (cHub c.1) 3 cVar0) (cBody (cTile c.1) (cLocal c) cVar0)) cBot

/-! ## Syntactic commuting diagram -/

@[simp] theorem code_bitF (j : ℕ) : code (bitF j) = cBit j := by
  simp [bitF, cBit, code_dia, code_beta]

@[simp] theorem code_hubTag (n : ℕ) : code (hubTag n) = cHub n := by
  simp [hubTag, highF, phaseBitB, phaseBitC, cHub, cHigh, cPhaseB, cPhaseC,
    code_and, code_diaIt, code_top]

@[simp] theorem code_tileTag (n : ℕ) : code (tileTag n) = cTile n := by
  simp [tileTag, highF, cTile, cHigh, code_and, code_diaIt, code_neg, code_dia, code_top]

@[simp] theorem code_phaseF (n : ℕ) (i : Fin 3) : code (phaseF n i) = cPhase n i.val := by
  have h0 : i = 0 ↔ i.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply Fin.ext; exact h
  have h1 : i = 1 ↔ i.val = 1 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply Fin.ext; exact h
  simp only [phaseF, cPhase, h0, h1]
  split
  · simp [phaseBitB, phaseBitC, cPhaseB, cPhaseC, code_and, code_neg]
  · split <;> simp [phaseBitB, phaseBitC, cPhaseB, cPhaseC, code_and, code_neg]

@[simp] theorem code_literalF (c j : ℕ) : code (literalF c j) = cLiteral c j := by
  unfold literalF cLiteral
  split <;> simp_all [code_neg]

@[simp] theorem code_patternF (k c : ℕ) : code (patternF k c) = cPattern k c := by
  simp only [patternF, cPattern, code_bigAnd, List.map_map, Function.comp_def, code_literalF]

@[simp] theorem code_labelF (n : ℕ) (t : Fin n) : code (labelF n t) = cLabel n t.val := by
  simp only [labelF, cLabel, code_bigOrD, List.map_map, Function.comp_def, code_patternF]

@[simp] theorem code_gboxD (t a : Formula) : code (gbox t a) = cGB (code t) (code a) := rfl
@[simp] theorem code_gdiaD (t a : Formula) : code (gdia t a) = cGD (code t) (code a) := rfl

theorem code_allowedD (n : ℕ) (p : PairList) (t : Fin n) :
    code (allowedF (fun u v : Fin n => decide ((u.val,v.val) ∈ p)) t) = cAllowed n p t.val := by
  unfold allowedF cAllowed
  apply code_some_nat
  intro u
  by_cases hu : (t.val,u.val) ∈ p <;> simp [hu, cBot, KUnif.code]

theorem code_localD (c : TilesetCode) : code (localF (decodeTileset c)) = cLocal c := by
  unfold localF cLocal
  rw [code_and]
  congr 1
  · apply code_all_nat
    intro i
    simp only [cSerial, code_imp, code_and, code_gdiaD, code_phaseF, code_tileTag]
    rfl
  · apply code_all_nat
    intro i
    unfold cEdges
    apply code_all_nat
    intro t
    simp only [cEdge, code_imp, code_and, code_orD, code_gboxD, code_phaseF, code_tileTag,
      code_labelF, decodeTileset, code_allowedD]
    rfl

theorem code_bodyD (t l a : Formula) :
    code (bodyF t l a) = cBody (code t) (code l) (code a) := by
  simp only [bodyF, cBody, crF, cCR, clF, cCL, code_and, code_imp, code_gboxD, code_gdiaD, code_top]

/-- Literal syntactic identity, rather than equivalence modulo K. -/
theorem code_domino (c : TilesetCode) : code (psiRaw (decodeTileset c)) = cDomino c := by
  by_cases hn : c.1 = 0
  · simp [psiRaw, cDomino, hn, code_top]
  · simp only [psiRaw, cDomino, ite_eq_right hn, code_imp, code_and, code_gammaF, B, code_bodyD,
      code_hubTag, code_tileTag, code_localD]
    rfl

/-! ## Arithmetic and list primitive recursion. -/

section Prim
variable {α : Type*} [Primcodable α]

theorem prOr {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cOr (f a) (g a) :=
  Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_append.comp hf hg)

theorem prBigOr {f : α → List (List ℕ)} (hf : Primrec f) :
    Primrec fun a => cBigOr (f a) := by
  have hs : Primrec₂ fun (_ : α) (p : List ℕ × List (List ℕ) × List ℕ) =>
      List.casesOn (motive := fun _ => List ℕ) p.2.1 p.1 (fun _ _ => cOr p.1 p.2.2) :=
    Primrec.list_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (prOr (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Primrec.list_rec hf (Primrec.const cBot) hs).of_eq fun a =>
    (cBigOr_eq_rec (f a)).symm

theorem pow2_iter (k : ℕ) : ((fun n : ℕ => n * 2)^[k]) 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]

theorem prPow2 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => 2 ^ f a :=
  (Primrec.nat_iterate hf (Primrec.const 1)
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun a => pow2_iter (f a)

theorem log2_findGreatest (n : ℕ) : Nat.findGreatest (fun j => 2 ^ j ≤ n) n = n.log2 := by
  by_cases h : n = 0
  · simp [h]
  · apply Nat.findGreatest_eq_iff.mpr
    refine ⟨Nat.log2_le_self n, fun _ => (Nat.le_log2 h).mp le_rfl, ?_⟩
    intro j hj _ hp
    exact (not_le_of_gt hj) ((Nat.le_log2 h).mpr hp)

theorem prLog2 : Primrec Nat.log2 := by
  have hp : PrimrecRel fun n j : ℕ => 2 ^ j ≤ n :=
    (Primrec.nat_le.comp (prPow2 Primrec.snd) Primrec.fst).primrecRel
  exact (Primrec.nat_findGreatest Primrec.id hp).of_eq log2_findGreatest

theorem prWidth {f : α → ℕ} (hf : Primrec f) : Primrec fun a => bitWidth (f a) :=
  Primrec.ite (Primrec.nat_le.comp hf (Primrec.const 1)) (Primrec.const 0)
    (Primrec.succ.comp (prLog2.comp (Primrec.nat_sub.comp hf (Primrec.const 1))))

theorem prTestBit {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).testBit (g a) :=
  ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hf (prPow2 hg))
    (Primrec.const 2)) (Primrec.const 1)).decide).of_eq fun _ =>
      Nat.testBit_eq_decide_div_mod_eq.symm

/-- Membership in a finite list of pairs. No oracle for tilability is used. -/
theorem prPairMem {p : α → PairList} {f g : α → ℕ} (hp : Primrec p)
    (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => (f a,g a) ∈ p a := by
  have he : PrimrecRel (fun x y : ℕ × ℕ => x = y) := Primrec.eq
  exact (he.exists_mem_list.comp hp (Primrec.pair hf hg)).of_eq fun a => by simp

/-- Filter the natural range by residue, with all parameters variable. -/
theorem prResidues {n t : α → ℕ} (hn : Primrec n) (ht : Primrec t) :
    Primrec fun a => (List.range (2 ^ bitWidth (n a))).filter
      (fun c => decide (c % n a = t a)) := by
  have hr : PrimrecRel fun (c : ℕ) (p : ℕ × ℕ) => c % p.1 = p.2 :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).primrecRel
  exact hr.listFilter.comp (Primrec.list_range.comp (prPow2 (prWidth hn))) (Primrec.pair hn ht)

/-! ## Composition for the actual domino builders -/

theorem prBit {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cBit (f a) :=
  primrec_cDia (primrec_cBeta hf)

theorem prHigh {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cHigh (f a) :=
  primrec_cDiaIt (Primrec.succ.comp (Primrec.nat_add.comp (prWidth hf) (Primrec.const 2)))
    (Primrec.const cTop)

theorem prPhaseB {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cPhaseB (f a) :=
  prBit (prWidth hf)

theorem prPhaseC {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cPhaseC (f a) :=
  prBit (Primrec.succ.comp (prWidth hf))

theorem prHub {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cHub (f a) :=
  primrec_cAnd (prHigh hf) (primrec_cAnd (prPhaseB hf) (prPhaseC hf))

theorem prTile {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cTile (f a) :=
  primrec_cAnd (prHigh hf) (primrec_cAnd (primrec_cNeg (prHub hf)) (primrec_cDia (prHub hf)))

theorem prPhase {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cPhase (f a) (g a) :=
  Primrec.ite (Primrec.eq.comp hg (Primrec.const 0))
    (primrec_cAnd (primrec_cNeg (prPhaseB hf)) (primrec_cNeg (prPhaseC hf)))
    (Primrec.ite (Primrec.eq.comp hg (Primrec.const 1))
      (primrec_cAnd (prPhaseB hf) (primrec_cNeg (prPhaseC hf)))
      (primrec_cAnd (primrec_cNeg (prPhaseB hf)) (prPhaseC hf)))

theorem prLiteral {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cLiteral (f a) (g a) := by
  exact (Primrec.cond (prTestBit hf hg) (prBit hg) (primrec_cNeg (prBit hg))).of_eq fun a => by
    cases h : (f a).testBit (g a) <;> simp [cLiteral,h]

theorem prPattern {k c : α → ℕ} (hk : Primrec k) (hc : Primrec c) :
    Primrec fun a => cPattern (k a) (c a) :=
  primrec_cBigAnd (Primrec.list_map (Primrec.list_range.comp hk)
    (prLiteral (hc.comp Primrec.fst) Primrec.snd).to₂)

theorem prLabel {n t : α → ℕ} (hn : Primrec n) (ht : Primrec t) :
    Primrec fun a => cLabel (n a) (t a) :=
  prBigOr (Primrec.list_map (prResidues hn ht)
    (prPattern ((prWidth hn).comp Primrec.fst) Primrec.snd).to₂)

theorem prGB {t a : α → List ℕ} (ht : Primrec t) (ha : Primrec a) :
    Primrec fun x => cGB (t x) (a x) := primrec_cBox (primrec_cImp ht ha)

theorem prGD {t a : α → List ℕ} (ht : Primrec t) (ha : Primrec a) :
    Primrec fun x => cGD (t x) (a x) := primrec_cDia (primrec_cAnd ht ha)

theorem prAllowed {n t : α → ℕ} {p : α → PairList} (hn : Primrec n) (hp : Primrec p)
    (ht : Primrec t) : Primrec fun a => cAllowed (n a) (p a) (t a) :=
  prBigOr (Primrec.list_map (Primrec.list_range.comp hn)
    (Primrec.ite (prPairMem (hp.comp Primrec.fst) (ht.comp Primrec.fst) Primrec.snd)
      (prLabel (hn.comp Primrec.fst) Primrec.snd) (Primrec.const cBot)).to₂)

theorem prShift {f : α → ℕ} (hf : Primrec f) (k : ℕ) :
    Primrec fun a => (f a+k)%3 :=
  Primrec.nat_mod.comp (Primrec.nat_add.comp hf (Primrec.const k)) (Primrec.const 3)

theorem prSerial {n i : α → ℕ} (hn : Primrec n) (hi : Primrec i) :
    Primrec fun a => cSerial (n a) (i a) :=
  primrec_cImp (prPhase hn hi)
    (primrec_cAnd (prGD (prTile hn) (prPhase hn (prShift hi 1)))
      (prGD (prTile hn) (prPhase hn (prShift hi 2))))

theorem prEdge {c : α → TilesetCode} {i t : α → ℕ}
    (hc : Primrec c) (hi : Primrec i) (ht : Primrec t) :
    Primrec fun a => cEdge (c a) (i a) (t a) := by
  have hn := Primrec.fst.comp hc
  have hh := Primrec.fst.comp (Primrec.snd.comp hc)
  have hv := Primrec.snd.comp (Primrec.snd.comp hc)
  exact primrec_cImp (primrec_cAnd (prPhase hn hi) (prLabel hn ht))
    (prGB (prTile hn) (prOr
      (primrec_cAnd (prPhase hn (prShift hi 1)) (prAllowed hn hh ht))
      (primrec_cAnd (prPhase hn (prShift hi 2)) (prAllowed hn hv ht))))

theorem prEdges {c : α → TilesetCode} {i : α → ℕ} (hc : Primrec c) (hi : Primrec i) :
    Primrec fun a => cEdges (c a) (i a) :=
  primrec_cBigAnd (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp hc))
    (prEdge (hc.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd).to₂)

theorem prLocal {c : α → TilesetCode} (hc : Primrec c) : Primrec fun a => cLocal (c a) :=
  primrec_cAnd (primrec_cBigAnd (Primrec.list_map (Primrec.const (List.range 3))
    (prSerial ((Primrec.fst.comp hc).comp Primrec.fst) Primrec.snd).to₂))
    (primrec_cBigAnd (Primrec.list_map (Primrec.const (List.range 3))
      (prEdges (hc.comp Primrec.fst) Primrec.snd).to₂))

theorem prCR {t a : α → List ℕ} (ht : Primrec t) (ha : Primrec a) :
    Primrec fun x => cCR (t x) (a x) := primrec_cImp (prGD ht (prGB ht ha)) (prGB ht (prGD ht ha))

theorem prCL {t a : α → List ℕ} (ht : Primrec t) (ha : Primrec a) :
    Primrec fun x => cCL (t x) (a x) := primrec_cImp (prGB ht ha) (prGB ht (prGB ht ha))

theorem prBody {t l a : α → List ℕ} (ht : Primrec t) (hl : Primrec l) (ha : Primrec a) :
    Primrec fun x => cBody (t x) (l x) (a x) :=
  primrec_cAnd (prGD ht (Primrec.const cTop))
    (primrec_cAnd (prGB ht (primrec_cAnd hl (prCR ht ha))) (prCL ht ha))

end Prim

theorem primrec_cDomino : Primrec cDomino :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const cTop)
    (primrec_cImp
      (primrec_cAnd (primrec_cGamma (prHub Primrec.fst) (Primrec.const 3) (Primrec.const cVar0))
        (prBody (prTile Primrec.fst) (prLocal Primrec.id) (Primrec.const cVar0)))
      (Primrec.const cBot))

theorem primrec_reductionCode : Primrec reductionCode :=
  (Primrec.encode.comp primrec_cDomino).of_eq fun c => by
    unfold reductionCode gnum
    rw [code_domino]

theorem computable_reductionCode : Computable reductionCode := primrec_reductionCode.to_comp

/-- Only the classical domino hardness theorem remains as an external input. -/
theorem undecidable_from_domino_hardness
    (h : ¬ ComputablePred (fun c : TilesetCode => ¬ codeTileable c)) : MainTheorem :=
  undecidable_from_domino h computable_reductionCode

theorem undecidable_all_from_domino_hardness
    (h : ¬ ComputablePred (fun c : TilesetCode => ¬ codeTileable c)) : MainTheoremAllFormulas :=
  undecidable_all_from_domino h computable_reductionCode

/-- The promise version makes no assumption on a hypothetical decider's
    behavior on invalid codes or formulas with additional variables. -/
theorem undecidable_promise_from_domino_hardness
    (h : ¬ ComputablePred (fun c : TilesetCode => ¬ codeTileable c)) : MainTheoremPromise := by
  rintro ⟨f,hf,hcorr⟩
  apply h
  refine ComputablePred.computable_iff.2
    ⟨fun c => f (reductionCode c), hf.comp computable_reductionCode, ?_⟩
  funext c
  apply propext
  show (¬ codeTileable c) ↔ f (gnum (psiRaw (decodeTileset c))) = true
  rw [hcorr _ (onlyP_psiRaw (decodeTileset c))]
  exact not_tileable_iff_unifiable (decodeTileset c)

end KDomino
