module

public import KUnif.Defs
public import Mathlib.Computability.Reduce

/-!
# The coding of formulas and the computability of `Φ_{u,v}`

* `code_injective`, `gnum_injective`: different formulas have different codes and different
  Gödel numbers (the codes are prefix codes);
* `primrec_code_phiF`: for a fixed presentation, the map `(u, v) ↦ code Φ_{u,v}` is primitive
  recursive. Every formula builder of `KUnif/Defs.lean` has a counterpart on codes (namespace
  `Code`), `code` commutes with the builders, and the counterparts are primitive recursive.
-/

@[expose] public section

namespace KUnif

open Formula

/-! ### Prefix codes -/

/-- The prefix property of `code`: a code is never a proper prefix of another code. -/
theorem code_append_inj :
    ∀ (A B : Formula) (l l' : List ℕ), code A ++ l = code B ++ l' → A = B ∧ l = l'
  | .var n, B, l, l', h => by
      cases B <;> simp_all [code]
  | .top, B, l, l', h => by
      cases B <;> simp_all [code]
  | .bot, B, l, l', h => by
      cases B <;> simp_all [code]
  | .and A₁ A₂, B, l, l', h => by
      cases B with
      | and B₁ B₂ =>
          simp only [code, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨rfl, h'⟩ := code_append_inj A₁ B₁ _ _ h
          obtain ⟨rfl, rfl⟩ := code_append_inj A₂ B₂ _ _ h'
          exact ⟨rfl, rfl⟩
      | _ => simp_all [code]
  | .or A₁ A₂, B, l, l', h => by
      cases B with
      | or B₁ B₂ =>
          simp only [code, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨rfl, h'⟩ := code_append_inj A₁ B₁ _ _ h
          obtain ⟨rfl, rfl⟩ := code_append_inj A₂ B₂ _ _ h'
          exact ⟨rfl, rfl⟩
      | _ => simp_all [code]
  | .imp A₁ A₂, B, l, l', h => by
      cases B with
      | imp B₁ B₂ =>
          simp only [code, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨rfl, h'⟩ := code_append_inj A₁ B₁ _ _ h
          obtain ⟨rfl, rfl⟩ := code_append_inj A₂ B₂ _ _ h'
          exact ⟨rfl, rfl⟩
      | _ => simp_all [code]
  | .box A₁, B, l, l', h => by
      cases B with
      | box B₁ =>
          simp only [code, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := code_append_inj A₁ B₁ _ _ h
          exact ⟨rfl, rfl⟩
      | _ => simp_all [code]

theorem code_injective : Function.Injective code := fun A B h =>
  (code_append_inj A B [] [] (by simpa using h)).1

/-- Different formulas have different Gödel numbers. -/
theorem gnum_injective : Function.Injective gnum := fun _ _ h =>
  code_injective (Encodable.encode_injective h)

/-! ### Builders on codes -/

namespace Code

/-- Code of `⊥`. -/
def cBot : List ℕ := [0]

/-- Code of `p₀`. -/
def cVar0 : List ℕ := [1, 0]

/-- Code of a conjunction. -/
def cAnd (a b : List ℕ) : List ℕ := 2 :: (a ++ b)

/-- Code of a disjunction. -/
def cOr (a b : List ℕ) : List ℕ := 3 :: (a ++ b)

/-- Code of an implication. -/
def cImp (a b : List ℕ) : List ℕ := 4 :: (a ++ b)

/-- Code of a box. -/
def cBox (a : List ℕ) : List ℕ := 5 :: a

/-- Code of a negation. -/
def cNeg (a : List ℕ) : List ℕ := cImp a cBot

/-- Code of `⊤`. -/
def cTop : List ℕ := [6]

/-- Code of a diamond. -/
def cDia (a : List ℕ) : List ℕ := cNeg (cBox (cNeg a))

/-- Code of an equivalence. -/
def cIff (a b : List ℕ) : List ℕ := cAnd (cImp a b) (cImp b a)

/-- Code of `◇ⁿ`. -/
def cDiaIt (n : ℕ) (a : List ℕ) : List ℕ := cDia^[n] a

/-- Code of `□ⁿ`. -/
def cBoxIt (n : ℕ) (a : List ℕ) : List ℕ := cBox^[n] a

/-- Code of a finite conjunction. -/
def cBigAnd : List (List ℕ) → List ℕ
  | [] => cTop
  | [a] => a
  | a :: b :: l => cAnd a (cBigAnd (b :: l))

/-- `cBigAnd` by the recursor of lists. -/
theorem cBigAnd_eq_rec : ∀ l : List (List ℕ),
    cBigAnd l = List.recOn (motive := fun _ => List ℕ) l cTop
      (fun a l IH => List.casesOn (motive := fun _ => List ℕ) l a (fun _ _ => cAnd a IH))
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
      rw [cBigAnd, cBigAnd_eq_rec (b :: l)]

/-- Code of `beta j`. -/
def cBeta (j : ℕ) : List ℕ := cAnd (cDiaIt j cTop) (cNeg (cDiaIt (j + 1) cTop))

/-- Code of `mu k j`. -/
def cMu (k j : ℕ) : List ℕ :=
  cAnd (cDiaIt (k + 4) cTop)
    (cAnd (cDia (cBeta j)) (cBigAnd ((List.range j).map fun i => cNeg (cDia (cBeta i)))))

/-- Code of `chiF k`. -/
def cChi (k : ℕ) : List ℕ := cDia (cBeta (k + 2))

/-- Code of `deltaF k`. -/
def cDelta (k : ℕ) : List ℕ := cAnd (cMu k 1) (cDia (cMu k 0))

/-- Code of `tbox k`. -/
def cTbox (k : ℕ) (a : List ℕ) : List ℕ := cBox (cImp (cDelta k) a)

/-- Code of `lbox k b`. -/
def cLbox (k b : ℕ) (a : List ℕ) : List ℕ := cBox (cImp (cMu k (b + 2)) (cTbox k a))

/-- Code of `wbox k w`. -/
def cWbox (k : ℕ) (w : List ℕ) (a : List ℕ) : List ℕ := w.foldr (cLbox k) a

/-- Code of `axiomA k P`. -/
def cAxiom (k : ℕ) (P : List (List ℕ × List ℕ)) (a : List ℕ) : List ℕ :=
  cAnd (cBigAnd (P.map fun e => cTbox k (cIff (cWbox k e.1 a) (cWbox k e.2 a))))
    (cBigAnd ((List.range k).map fun b => cImp (cTbox k a) (cTbox k (cLbox k b a))))

/-- Code of `targetD k u v`. -/
def cTarget (k : ℕ) (u v : List ℕ) : List ℕ :=
  cTbox k (cIff (cWbox k u (cChi k)) (cWbox k v (cChi k)))

/-- Code of `gammaF U d`. -/
def cGamma (U : List ℕ) (d : ℕ) (a : List ℕ) : List ℕ :=
  cAnd U (cBigAnd ((List.range (2 * d + 2)).map fun r =>
    cAnd (cImp a (cBoxIt (r + 1) (cImp U a))) (cImp (cNeg a) (cBoxIt (r + 1) (cImp U (cNeg a))))))

/-- Code of `thetaF k P`. -/
def cTheta (k : ℕ) (P : List (List ℕ × List ℕ)) : List ℕ :=
  cAnd (cGamma (cMu k 0) (depthBound P) cVar0) (cAxiom k P cVar0)

/-- Code of `phiF k P u v`. -/
def cPhi (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ) : List ℕ :=
  cImp (cTheta k P) (cTarget k u v)

end Code

open Code

/-! ### `code` commutes with the builders -/

section CodeEq

theorem code_and (A B : Formula) : code (.and A B) = cAnd (code A) (code B) := rfl
theorem code_imp (A B : Formula) : code (.imp A B) = cImp (code A) (code B) := rfl
theorem code_box (A : Formula) : code (.box A) = cBox (code A) := rfl
theorem code_neg (A : Formula) : code (Formula.neg A) = cNeg (code A) := rfl
theorem code_top : code Formula.top = cTop := rfl
theorem code_dia (A : Formula) : code (Formula.dia A) = cDia (code A) := rfl
theorem code_iff (A B : Formula) : code (Formula.iff A B) = cIff (code A) (code B) := rfl

theorem code_diaIt (A : Formula) : ∀ n, code (diaIt n A) = cDiaIt n (code A)
  | 0 => rfl
  | n + 1 => by
      rw [cDiaIt, Function.iterate_succ_apply', ← cDiaIt, ← code_diaIt A n]
      rfl

theorem code_boxIt (A : Formula) : ∀ n, code (boxIt n A) = cBoxIt n (code A)
  | 0 => rfl
  | n + 1 => by
      rw [cBoxIt, Function.iterate_succ_apply', ← cBoxIt, ← code_boxIt A n]
      rfl

theorem code_bigAnd : ∀ l : List Formula, code (bigAnd l) = cBigAnd (l.map code)
  | [] => rfl
  | [_] => rfl
  | A :: B :: l => by
      rw [bigAnd, code_and, code_bigAnd (B :: l)]
      rfl

theorem code_beta (j : ℕ) : code (beta j) = cBeta j := by
  simp only [beta, code_and, code_neg, code_diaIt, code_top, cBeta]

theorem code_mu (k j : ℕ) : code (mu k j) = cMu k j := by
  simp only [mu, code_and, code_neg, code_dia, code_diaIt, code_top, code_beta,
    code_bigAnd, List.map_map, Function.comp_def, cMu]

theorem code_deltaF (k : ℕ) : code (deltaF k) = cDelta k := by
  simp only [deltaF, cellF, hubF, code_and, code_dia, code_mu, cDelta]

theorem code_chiF (k : ℕ) : code (chiF k) = cChi k := by
  simp only [chiF, code_dia, code_beta, cChi]

theorem code_tbox (k : ℕ) (A : Formula) : code (tbox k A) = cTbox k (code A) := by
  simp only [tbox, code_box, code_imp, code_deltaF, cTbox]

theorem code_lbox (k a : ℕ) (A : Formula) : code (lbox k a A) = cLbox k a (code A) := by
  simp only [lbox, edgeF, code_box, code_imp, code_mu, code_tbox, cLbox]

theorem code_wbox (k : ℕ) (A : Formula) :
    ∀ w : List ℕ, code (wbox k w A) = cWbox k w (code A)
  | [] => rfl
  | a :: w => by
      have h := code_wbox k A w
      simp only [wbox, cWbox, List.foldr_cons] at h ⊢
      rw [code_lbox, h]

theorem code_axiomA (k : ℕ) (P : List (List ℕ × List ℕ)) (A : Formula) :
    code (axiomA k P A) = cAxiom k P (code A) := by
  simp only [axiomA, code_and, code_bigAnd, List.map_map, Function.comp_def, code_tbox,
    code_iff, code_wbox, code_imp, code_lbox, cAxiom]

theorem code_targetD (k : ℕ) (u v : List ℕ) : code (targetD k u v) = cTarget k u v := by
  simp only [targetD, code_tbox, code_iff, code_wbox, code_chiF, cTarget]

theorem code_gammaF (U : Formula) (d : ℕ) (A : Formula) :
    code (gammaF U d A) = cGamma (code U) d (code A) := by
  simp only [gammaF, code_and, code_bigAnd, List.map_map, Function.comp_def, code_imp, code_neg,
    code_boxIt, cGamma]

theorem code_thetaF (k : ℕ) (P : List (List ℕ × List ℕ)) : code (thetaF k P) = cTheta k P := by
  simp only [thetaF, hubF, code_and, code_gammaF, code_mu, code_axiomA, cTheta]
  rfl

theorem code_phiF (k : ℕ) (P : List (List ℕ × List ℕ)) (u v : List ℕ) :
    code (phiF k P u v) = cPhi k P u v := by
  simp only [phiF, code_imp, code_thetaF, code_targetD, cPhi]

end CodeEq

/-! ### The code builders are primitive recursive -/

section Prim

variable {α : Type*} [Primcodable α]

theorem primrec_cAnd {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cAnd (f a) (g a) :=
  Primrec.list_cons.comp (Primrec.const 2) (Primrec.list_append.comp hf hg)

theorem primrec_cImp {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cImp (f a) (g a) :=
  Primrec.list_cons.comp (Primrec.const 4) (Primrec.list_append.comp hf hg)

theorem primrec_cBox {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => cBox (f a) :=
  Primrec.list_cons.comp (Primrec.const 5) hf

theorem primrec_cNeg {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => cNeg (f a) :=
  primrec_cImp hf (Primrec.const cBot)

theorem primrec_cDia {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => cDia (f a) :=
  primrec_cNeg (primrec_cBox (primrec_cNeg hf))

theorem primrec_cIff {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cIff (f a) (g a) :=
  primrec_cAnd (primrec_cImp hf hg) (primrec_cImp hg hf)

theorem primrec_cDiaIt {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cDiaIt (f a) (g a) :=
  Primrec.nat_iterate hf hg (primrec_cDia Primrec.snd).to₂

theorem primrec_cBoxIt {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cBoxIt (f a) (g a) :=
  Primrec.nat_iterate hf hg (primrec_cBox Primrec.snd).to₂

theorem primrec_cBigAnd {f : α → List (List ℕ)} (hf : Primrec f) :
    Primrec fun a => cBigAnd (f a) := by
  have hstep : Primrec₂ fun (_ : α) (p : List ℕ × List (List ℕ) × List ℕ) =>
      List.casesOn (motive := fun _ => List ℕ) p.2.1 p.1 (fun _ _ => cAnd p.1 p.2.2) :=
    Primrec.list_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (primrec_cAnd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact (Primrec.list_rec hf (Primrec.const cTop) hstep).of_eq fun a =>
    (cBigAnd_eq_rec (f a)).symm

theorem primrec_cBeta {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cBeta (f a) :=
  primrec_cAnd (primrec_cDiaIt hf (Primrec.const cTop))
    (primrec_cNeg (primrec_cDiaIt (Primrec.succ.comp hf) (Primrec.const cTop)))

theorem primrec_cMu {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cMu (f a) (g a) :=
  primrec_cAnd (primrec_cDiaIt (Primrec.nat_add.comp hf (Primrec.const 4)) (Primrec.const cTop))
    (primrec_cAnd (primrec_cDia (primrec_cBeta hg))
      (primrec_cBigAnd (Primrec.list_map (Primrec.list_range.comp hg)
        (primrec_cNeg (primrec_cDia (primrec_cBeta Primrec.snd))).to₂)))

theorem primrec_cChi {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cChi (f a) :=
  primrec_cDia (primrec_cBeta (Primrec.nat_add.comp hf (Primrec.const 2)))

theorem primrec_cDelta {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cDelta (f a) :=
  primrec_cAnd (primrec_cMu hf (Primrec.const 1)) (primrec_cDia (primrec_cMu hf (Primrec.const 0)))

theorem primrec_cTbox {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cTbox (f a) (g a) :=
  primrec_cBox (primrec_cImp (primrec_cDelta hf) hg)

theorem primrec_cLbox {f g : α → ℕ} {h : α → List ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => cLbox (f a) (g a) (h a) :=
  primrec_cBox (primrec_cImp (primrec_cMu hf (Primrec.nat_add.comp hg (Primrec.const 2)))
    (primrec_cTbox hf hh))

theorem primrec_cWbox {f : α → ℕ} {g h : α → List ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => cWbox (f a) (g a) (h a) :=
  Primrec.list_foldr hg hh
    (primrec_cLbox (hf.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_cAxiom {f : α → ℕ} {g : α → List (List ℕ × List ℕ)} {h : α → List ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => cAxiom (f a) (g a) (h a) :=
  primrec_cAnd
    (primrec_cBigAnd (Primrec.list_map hg
      (primrec_cTbox (hf.comp Primrec.fst)
        (primrec_cIff
          (primrec_cWbox (hf.comp Primrec.fst) (Primrec.fst.comp Primrec.snd) (hh.comp Primrec.fst))
          (primrec_cWbox (hf.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
            (hh.comp Primrec.fst)))).to₂))
    (primrec_cBigAnd (Primrec.list_map (Primrec.list_range.comp hf)
      (primrec_cImp (primrec_cTbox (hf.comp Primrec.fst) (hh.comp Primrec.fst))
        (primrec_cTbox (hf.comp Primrec.fst)
          (primrec_cLbox (hf.comp Primrec.fst) Primrec.snd (hh.comp Primrec.fst)))).to₂))

theorem primrec_cTarget {f : α → ℕ} {g h : α → List ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => cTarget (f a) (g a) (h a) :=
  primrec_cTbox hf (primrec_cIff (primrec_cWbox hf hg (primrec_cChi hf))
    (primrec_cWbox hf hh (primrec_cChi hf)))

theorem primrec_cGamma {f : α → List ℕ} {g : α → ℕ} {h : α → List ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => cGamma (f a) (g a) (h a) :=
  primrec_cAnd hf (primrec_cBigAnd (Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hg) (Primrec.const 2)))
    (primrec_cAnd
      (primrec_cImp (hh.comp Primrec.fst)
        (primrec_cBoxIt (Primrec.succ.comp Primrec.snd)
          (primrec_cImp (hf.comp Primrec.fst) (hh.comp Primrec.fst))))
      (primrec_cImp (primrec_cNeg (hh.comp Primrec.fst))
        (primrec_cBoxIt (Primrec.succ.comp Primrec.snd)
          (primrec_cImp (hf.comp Primrec.fst) (primrec_cNeg (hh.comp Primrec.fst)))))).to₂))

theorem primrec_maxRelLen {f : α → List (List ℕ × List ℕ)} (hf : Primrec f) :
    Primrec fun a => maxRelLen (f a) :=
  Primrec.list_foldr hf (Primrec.const 0)
    (Primrec.nat_max.comp
      (Primrec.nat_max.comp
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_depthBound {f : α → List (List ℕ × List ℕ)} (hf : Primrec f) :
    Primrec fun a => depthBound (f a) :=
  Primrec.nat_max.comp (Primrec.const 3)
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_maxRelLen hf)))

theorem primrec_cTheta {f : α → ℕ} {g : α → List (List ℕ × List ℕ)} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => cTheta (f a) (g a) :=
  primrec_cAnd
    (primrec_cGamma (primrec_cMu hf (Primrec.const 0)) (primrec_depthBound hg)
      (Primrec.const cVar0))
    (primrec_cAxiom hf hg (Primrec.const cVar0))

theorem primrec_cPhi {f : α → ℕ} {g : α → List (List ℕ × List ℕ)} {h h' : α → List ℕ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hh' : Primrec h') :
    Primrec fun a => cPhi (f a) (g a) (h a) (h' a) :=
  primrec_cImp (primrec_cTheta hf hg) (primrec_cTarget hf hh hh')

end Prim

/-! ### The reduction for a fixed presentation -/

/-- For a fixed presentation, `(u, v) ↦ code Φ_{u,v}` is primitive recursive. -/
theorem primrec_code_phiF (k : ℕ) (P : List (List ℕ × List ℕ)) :
    Primrec fun y : List ℕ × List ℕ => code (phiF k P y.1 y.2) := by
  simp only [code_phiF]
  exact primrec_cPhi (Primrec.const k) (Primrec.const P) Primrec.fst Primrec.snd

/-- For a fixed presentation, `(u, v) ↦ gnum Φ_{u,v}` is primitive recursive. -/
theorem primrec_gnum_phiF (k : ℕ) (P : List (List ℕ × List ℕ)) :
    Primrec fun y : List ℕ × List ℕ => gnum (phiF k P y.1 y.2) :=
  Primrec.encode.comp (primrec_code_phiF k P)

end KUnif
