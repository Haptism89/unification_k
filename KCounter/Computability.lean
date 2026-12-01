module

public import KCounter.Bridge
public import KUnif.Computability

/-!
# The reduction can be computed

* `Primcodable` structures on configurations (triples of numbers) and on commands (a sum of
  products of numbers), hence on programs of commands (lists of pairs);
* `kcode f`: the code `KUnif.code (toKUnif f)` of the translation of a formula of `KCounter`.
  Every formula builder of `KCounter` used by `inputOne` has a counterpart on codes, `kcode`
  commutes with the builders, and the counterparts are primitive recursive (the method of
  `KUnif/Computability.lean`);
* `primrec_gnum_inputOne_compile`: the map
  `(P, a, b) ↦ gnum (toKUnif (inputOne (compile P) a b))` is primitive recursive.
-/

@[expose] public section

namespace KCounter.Computability

open Machine Codes Simulation ReductionInput SourceMachine Bridge GroundSelector
open KUnif.Code (cBot cVar0 cAnd cNeg cDia cDiaIt)
open KUnif (primrec_cAnd primrec_cNeg primrec_cDia primrec_cDiaIt)

/-! ### Encodings of configurations and commands -/

/-- Configurations as triples of numbers. -/
def configEquiv : Config ≃ ℕ × ℕ × ℕ where
  toFun c := (c.state, c.first, c.second)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance primcodableConfig : Primcodable Config := Primcodable.ofEquiv _ configEquiv

/-- Commands as elements of a sum type. -/
def commandEquiv : Command ≃ ℕ ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ Unit where
  toFun
    | .inc1 t => .inl t
    | .inc2 t => .inr (.inl t)
    | .test1 t u => .inr (.inr (.inl (t, u)))
    | .test2 t u => .inr (.inr (.inr (.inl (t, u))))
    | .halt => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl t => .inc1 t
    | .inr (.inl t) => .inc2 t
    | .inr (.inr (.inl x)) => .test1 x.1 x.2
    | .inr (.inr (.inr (.inl x))) => .test2 x.1 x.2
    | .inr (.inr (.inr (.inr _))) => .halt
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with t | t | ⟨t, u⟩ | ⟨t, u⟩ | ⟨⟩ <;> rfl

instance primcodableCommand : Primcodable Command := Primcodable.ofEquiv _ commandEquiv

/-- Definition by cases on a command. -/
def cmdCases {σ : Type} (f₁ f₂ : ℕ → σ) (f₃ f₄ : ℕ → ℕ → σ) (f₅ : σ) : Command → σ
  | .inc1 t => f₁ t
  | .inc2 t => f₂ t
  | .test1 t u => f₃ t u
  | .test2 t u => f₄ t u
  | .halt => f₅

section Prim

variable {α : Type} [Primcodable α]

theorem primrec_state : Primrec Config.state :=
  (Primrec.fst.comp (Primrec.of_equiv (e := configEquiv))).of_eq fun _ => rfl

theorem primrec_first : Primrec Config.first :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := configEquiv)))).of_eq fun _ => rfl

theorem primrec_second : Primrec Config.second :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := configEquiv)))).of_eq fun _ => rfl

theorem primrec_cmdCases {σ : Type} [Primcodable σ] {c : α → Command} {f₁ f₂ : α → ℕ → σ}
    {f₃ f₄ : α → ℕ → ℕ → σ} {f₅ : α → σ} (hc : Primrec c) (h₁ : Primrec₂ f₁)
    (h₂ : Primrec₂ f₂) (h₃ : Primrec₂ fun a (x : ℕ × ℕ) => f₃ a x.1 x.2)
    (h₄ : Primrec₂ fun a (x : ℕ × ℕ) => f₄ a x.1 x.2) (h₅ : Primrec f₅) :
    Primrec fun a => cmdCases (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) (c a) := by
  have h₄₅ : Primrec₂ fun a (r : (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => σ) r (fun x => f₄ a x.1 x.2) (fun _ => f₅ a) :=
    Primrec.sumCasesOn Primrec.snd (h₄.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (h₅.comp (Primrec.fst.comp Primrec.fst)).to₂
  have h₃₅ : Primrec₂ fun a (r : (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => σ) r (fun x => f₃ a x.1 x.2)
        (fun r => Sum.casesOn (motive := fun _ => σ) r (fun x => f₄ a x.1 x.2)
          (fun _ => f₅ a)) :=
    Primrec.sumCasesOn Primrec.snd (h₃.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (h₄₅.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have h₂₅ : Primrec₂ fun a (r : ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ Unit) =>
      Sum.casesOn (motive := fun _ => σ) r (f₂ a)
        (fun r => Sum.casesOn (motive := fun _ => σ) r (fun x => f₃ a x.1 x.2)
          (fun r => Sum.casesOn (motive := fun _ => σ) r (fun x => f₄ a x.1 x.2)
            (fun _ => f₅ a))) :=
    Primrec.sumCasesOn Primrec.snd (h₂.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (h₃₅.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have h := Primrec.sumCasesOn ((Primrec.of_equiv (e := commandEquiv)).comp hc) h₁ h₂₅
  refine h.of_eq fun a => ?_
  cases c a <;> rfl

end Prim

/-! ### Codes of the formulas of `KCounter` -/

/-- The code of the translation of a formula of `KCounter`. -/
def kcode (f : Formula) : List ℕ := KUnif.code (toKUnif f)

/-- Code of `⊤ = ¬⊥`. -/
def cTopK : List ℕ := cNeg cBot

/-- Code of a disjunction `¬(¬a ∧ ¬b)`. -/
def cDisj (a b : List ℕ) : List ℕ := cNeg (cAnd (cNeg a) (cNeg b))

/-- Code of an implication `¬a ∨ b`. -/
def cImpl (a b : List ℕ) : List ℕ := cDisj (cNeg a) b

/-- Code of a box `¬◇¬a`. -/
def cBoxK (a : List ℕ) : List ℕ := cNeg (cDia (cNeg a))

/-- Code of `boxN n a`. -/
def cBoxN (n : ℕ) (a : List ℕ) : List ℕ := cBoxK^[n] a

/-- Code of `orList`. -/
def cOrList (l : List (List ℕ)) : List ℕ := l.foldr cDisj cBot

/-- Code of `andList`. -/
def cAndList (l : List (List ℕ)) : List ℕ := l.foldr cAnd cTopK

/-- Code of `allWithin d a`. -/
def cAllWithin (d : ℕ) (a : List ℕ) : List ℕ :=
  cAndList ((List.range (d + 1)).map fun n => cBoxN n a)

/-- Code of `agree U p d`. -/
def cAgree (U p : List ℕ) (d : ℕ) : List ℕ :=
  cDisj (cAllWithin d (cImpl U p)) (cAllWithin d (cImpl U (cNeg p)))

/-- Code of `beta j`. -/
def cBetaK (j : ℕ) : List ℕ := cAnd (cDiaIt j cTopK) (cNeg (cDiaIt (j + 1) cTopK))

/-- Code of `lowerMarkers j`. -/
def cLower (j : ℕ) : List ℕ := cOrList ((List.range j).map fun i => cDia (cBetaK i))

/-- Code of `tag M j`. -/
def cTag (M j : ℕ) : List ℕ :=
  cAnd (cDiaIt (M + 1) cTopK) (cAnd (cDia (cBetaK j)) (cNeg (cLower j)))

/-- Code of `hub M`. -/
def cHub (M : ℕ) : List ℕ := cTag M 0

/-- Code of `track1 M`. -/
def cTrack1 (M : ℕ) : List ℕ := cAnd (cTag M 1) (cDia (cHub M))

/-- Code of `track2 M`. -/
def cTrack2 (M : ℕ) : List ℕ := cAnd (cTag M 2) (cDia (cHub M))

/-- Code of `record M s`. -/
def cRecord (M s : ℕ) : List ℕ := cTag M (s + 3)

/-- Code of `num T n`. -/
def cNum (T : List ℕ) (n : ℕ) : List ℕ :=
  (fun r => cAnd T (cDia r))^[n] (cAnd T (cNeg (cDia T)))

/-- Code of `obs M s a b`. -/
def cObs (M s : ℕ) (a b : List ℕ) : List ℕ :=
  cDia (cAnd (cRecord M s) (cAnd (cDia a) (cDia b)))

/-- Code of `config M c`. -/
def cConfig (M : ℕ) (c : Config) : List ℕ :=
  cObs M c.state (cNum (cTrack1 M) c.first) (cNum (cTrack2 M) c.second)

/-- Code of `L1 M p`. -/
def cL1 (M : ℕ) (p : List ℕ) : List ℕ := cAnd (cTrack1 M) p

/-- Code of `L2 M p`. -/
def cL2 (M : ℕ) (p : List ℕ) : List ℕ := cAnd (cTrack2 M) p

/-- Code of `L1plus M p`. -/
def cL1plus (M : ℕ) (p : List ℕ) : List ℕ := cAnd (cTrack1 M) (cDia (cL1 M p))

/-- Code of `L2plus M p`. -/
def cL2plus (M : ℕ) (p : List ℕ) : List ℕ := cAnd (cTrack2 M) (cDia (cL2 M p))

/-- Code of `lhs M i p`. -/
def cLhs (M : ℕ) (i : Instr) (p : List ℕ) : List ℕ :=
  match i.act with
  | .inc1 => cObs M i.src (cL1 M p) (cL2 M p)
  | .dec1 => cObs M i.src (cL1plus M p) (cL2 M p)
  | .zero1 => cObs M i.src (cNum (cTrack1 M) 0) (cL2 M p)
  | .inc2 => cObs M i.src (cL1 M p) (cL2 M p)
  | .dec2 => cObs M i.src (cL1 M p) (cL2plus M p)
  | .zero2 => cObs M i.src (cL1 M p) (cNum (cTrack2 M) 0)

/-- Code of `rhs M i p`. -/
def cRhs (M : ℕ) (i : Instr) (p : List ℕ) : List ℕ :=
  match i.act with
  | .inc1 => cObs M i.dst (cL1plus M p) (cL2 M p)
  | .dec1 => cObs M i.dst (cL1 M p) (cL2 M p)
  | .zero1 => cObs M i.dst (cNum (cTrack1 M) 0) (cL2 M p)
  | .inc2 => cObs M i.dst (cL1 M p) (cL2plus M p)
  | .dec2 => cObs M i.dst (cL1 M p) (cL2 M p)
  | .zero2 => cObs M i.dst (cL1 M p) (cNum (cTrack2 M) 0)

/-- Code of `rule M i p`. -/
def cRule (M : ℕ) (i : Instr) (p : List ℕ) : List ℕ := cImpl (cLhs M i p) (cRhs M i p)

/-- Code of `program M P p`. -/
def cProgram (M : ℕ) (P : Program) (p : List ℕ) : List ℕ := cAndList (P.map fun i => cRule M i p)

/-- Code of `instanceOne M P a b p`. -/
def cInstanceOne (M : ℕ) (P : Program) (a b : Config) (p : List ℕ) : List ℕ :=
  cImpl (cAndList [cHub M, cConfig M a, cProgram M P p, cAgree (cHub M) p 8]) (cConfig M b)

/-! ### `kcode` commutes with the builders -/

section CodeEq

theorem kcode_bot : kcode .bot = cBot := rfl
theorem kcode_var (n : ℕ) : kcode (.var n) = [1, n] := rfl
theorem kcode_neg (a : Formula) : kcode (.neg a) = cNeg (kcode a) := rfl
theorem kcode_conj (a b : Formula) : kcode (.conj a b) = cAnd (kcode a) (kcode b) := rfl
theorem kcode_dia (a : Formula) : kcode (.dia a) = cDia (kcode a) := rfl
theorem kcode_top : kcode top = cTopK := rfl
theorem kcode_disj (a b : Formula) : kcode (disj a b) = cDisj (kcode a) (kcode b) := rfl
theorem kcode_impl (a b : Formula) : kcode (impl a b) = cImpl (kcode a) (kcode b) := rfl
theorem kcode_box (a : Formula) : kcode (box a) = cBoxK (kcode a) := rfl

theorem kcode_diaN (a : Formula) : ∀ n, kcode (diaN n a) = cDiaIt n (kcode a)
  | 0 => rfl
  | n + 1 => by
      rw [cDiaIt, Function.iterate_succ_apply', ← cDiaIt, ← kcode_diaN a n]
      rfl

theorem kcode_boxN (a : Formula) : ∀ n, kcode (boxN n a) = cBoxN n (kcode a)
  | 0 => rfl
  | n + 1 => by
      rw [cBoxN, Function.iterate_succ_apply', ← cBoxN, ← kcode_boxN a n]
      rfl

theorem kcode_orList : ∀ l : List Formula, kcode (orList l) = cOrList (l.map kcode)
  | [] => rfl
  | a :: l => by
      change cDisj (kcode a) (kcode (orList l)) = cDisj (kcode a) (cOrList (l.map kcode))
      rw [kcode_orList l]

theorem kcode_andList : ∀ l : List Formula, kcode (andList l) = cAndList (l.map kcode)
  | [] => rfl
  | a :: l => by
      change cAnd (kcode a) (kcode (andList l)) = cAnd (kcode a) (cAndList (l.map kcode))
      rw [kcode_andList l]

theorem kcode_allWithin (d : ℕ) (a : Formula) :
    kcode (allWithin d a) = cAllWithin d (kcode a) := by
  simp only [allWithin, kcode_andList, List.map_map, Function.comp_def, kcode_boxN, cAllWithin]

theorem kcode_agree (U p : Formula) (d : ℕ) :
    kcode (agree U p d) = cAgree (kcode U) (kcode p) d := by
  simp only [agree, kcode_disj, kcode_allWithin, kcode_impl, kcode_neg, cAgree]

theorem kcode_beta (j : ℕ) : kcode (beta j) = cBetaK j := by
  simp only [beta, kcode_conj, kcode_neg, kcode_diaN, kcode_top, cBetaK]

theorem kcode_lowerMarkers (j : ℕ) : kcode (lowerMarkers j) = cLower j := by
  simp only [lowerMarkers, kcode_orList, List.map_map, Function.comp_def, kcode_dia, kcode_beta,
    cLower]

theorem kcode_tag (M j : ℕ) : kcode (tag M j) = cTag M j := by
  simp only [tag, kcode_conj, kcode_diaN, kcode_top, kcode_dia, kcode_beta, kcode_neg,
    kcode_lowerMarkers, cTag]

theorem kcode_hub (M : ℕ) : kcode (hub M) = cHub M := kcode_tag M 0

theorem kcode_track1 (M : ℕ) : kcode (track1 M) = cTrack1 M := by
  simp only [track1, kcode_conj, kcode_dia, kcode_tag, kcode_hub, cTrack1]

theorem kcode_track2 (M : ℕ) : kcode (track2 M) = cTrack2 M := by
  simp only [track2, kcode_conj, kcode_dia, kcode_tag, kcode_hub, cTrack2]

theorem kcode_record (M s : ℕ) : kcode (record M s) = cRecord M s := kcode_tag M (s + 3)

theorem kcode_num (T : Formula) : ∀ n, kcode (num T n) = cNum (kcode T) n
  | 0 => rfl
  | n + 1 => by
      rw [cNum, Function.iterate_succ_apply', ← cNum, ← kcode_num T n]
      rfl

theorem kcode_obs (M s : ℕ) (a b : Formula) :
    kcode (obs M s a b) = cObs M s (kcode a) (kcode b) := by
  simp only [obs, kcode_dia, kcode_conj, kcode_record, cObs]

theorem kcode_config (M : ℕ) (c : Config) : kcode (config M c) = cConfig M c := by
  simp only [config, n1, n2, kcode_obs, kcode_num, kcode_track1, kcode_track2, cConfig]

theorem kcode_L1 (M : ℕ) (p : Formula) : kcode (L1 M p) = cL1 M (kcode p) := by
  simp only [L1, kcode_conj, kcode_track1, cL1]

theorem kcode_L2 (M : ℕ) (p : Formula) : kcode (L2 M p) = cL2 M (kcode p) := by
  simp only [L2, kcode_conj, kcode_track2, cL2]

theorem kcode_L1plus (M : ℕ) (p : Formula) : kcode (L1plus M p) = cL1plus M (kcode p) := by
  simp only [L1plus, kcode_conj, kcode_dia, kcode_track1, kcode_L1, cL1plus]

theorem kcode_L2plus (M : ℕ) (p : Formula) : kcode (L2plus M p) = cL2plus M (kcode p) := by
  simp only [L2plus, kcode_conj, kcode_dia, kcode_track2, kcode_L2, cL2plus]

theorem kcode_lhs (M : ℕ) (i : Instr) (p : Formula) : kcode (lhs M i p) = cLhs M i (kcode p) := by
  obtain ⟨s, t, act⟩ := i
  cases act <;>
    simp only [lhs, cLhs, kcode_obs, kcode_L1, kcode_L2, kcode_L1plus, kcode_L2plus, n1, n2,
      kcode_num, kcode_track1, kcode_track2]

theorem kcode_rhs (M : ℕ) (i : Instr) (p : Formula) : kcode (rhs M i p) = cRhs M i (kcode p) := by
  obtain ⟨s, t, act⟩ := i
  cases act <;>
    simp only [rhs, cRhs, kcode_obs, kcode_L1, kcode_L2, kcode_L1plus, kcode_L2plus, n1, n2,
      kcode_num, kcode_track1, kcode_track2]

theorem kcode_rule (M : ℕ) (i : Instr) (p : Formula) :
    kcode (rule M i p) = cRule M i (kcode p) := by
  simp only [rule, kcode_impl, kcode_lhs, kcode_rhs, cRule]

theorem kcode_program (M : ℕ) (P : Program) (p : Formula) :
    kcode (program M P p) = cProgram M P (kcode p) := by
  simp only [program, kcode_andList, List.map_map, Function.comp_def, kcode_rule, cProgram]

theorem kcode_instanceOne (M : ℕ) (P : Program) (a b : Config) (p : Formula) :
    kcode (instanceOne M P a b p) = cInstanceOne M P a b (kcode p) := by
  simp only [instanceOne, kcode_impl, kcode_andList, List.map_cons, List.map_nil, kcode_hub,
    kcode_config, kcode_program, kcode_agree, cInstanceOne]

theorem kcode_inputOne (P : Program) (a b : Config) :
    kcode (inputOne P a b) = cInstanceOne (typeCount P a b) P a b cVar0 :=
  kcode_instanceOne _ P a b (.var 0)

end CodeEq

/-! ### Programs of commands -/

/-- The codes of the rules of the instructions of one command. -/
def cCmdRules (M : ℕ) (p : List ℕ) (e : ℕ × Command) : List (List ℕ) :=
  (expand e.1 e.2).map fun i => cRule M i p

/-- The largest state of the instructions of one command. -/
def cmdMax (e : ℕ × Command) : ℕ := programMax (expand e.1 e.2)

theorem compile_map {β : Type} (f : Instr → β) (P : SourceProgram) :
    (compile P).map f = P.flatMap fun e => (expand e.1 e.2).map f := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨s, c⟩ := e
    simp only [compile, List.map_append, ih, List.flatMap_cons]

theorem cProgram_compile (M : ℕ) (P : SourceProgram) (p : List ℕ) :
    cProgram M (compile P) p = cAndList (P.flatMap (cCmdRules M p)) := by
  simp only [cProgram, compile_map]
  rfl

theorem programMax_append (L₁ L₂ : Program) :
    programMax (L₁ ++ L₂) = max (programMax L₁) (programMax L₂) := by
  induction L₁ with
  | nil => simp [programMax]
  | cons i L ih => simp only [List.cons_append, programMax, ih, max_assoc]

theorem programMax_compile (P : SourceProgram) :
    programMax (compile P) = P.foldr (fun e m => max (cmdMax e) m) 0 := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨s, c⟩ := e
    simp only [compile, programMax_append, ih, List.foldr_cons, cmdMax]

theorem cCmdRules_eq (M : ℕ) (p : List ℕ) (e : ℕ × Command) :
    cCmdRules M p e = cmdCases
      (fun t => [cRule M ⟨e.1, t, .inc1⟩ p]) (fun t => [cRule M ⟨e.1, t, .inc2⟩ p])
      (fun t u => [cRule M ⟨e.1, t, .dec1⟩ p, cRule M ⟨e.1, u, .zero1⟩ p])
      (fun t u => [cRule M ⟨e.1, t, .dec2⟩ p, cRule M ⟨e.1, u, .zero2⟩ p]) [] e.2 := by
  obtain ⟨s, c⟩ := e
  cases c <;> rfl

theorem cmdMax_eq (e : ℕ × Command) :
    cmdMax e = cmdCases (fun t => max (max e.1 t) 0) (fun t => max (max e.1 t) 0)
      (fun t u => max (max e.1 t) (max (max e.1 u) 0))
      (fun t u => max (max e.1 t) (max (max e.1 u) 0)) 0 e.2 := by
  obtain ⟨s, c⟩ := e
  cases c <;> rfl

/-! ### The builders on codes are primitive recursive -/

section Prim

variable {α : Type} [Primcodable α]

theorem primrec_cDisj {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cDisj (f a) (g a) :=
  primrec_cNeg (primrec_cAnd (primrec_cNeg hf) (primrec_cNeg hg))

theorem primrec_cImpl {f g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cImpl (f a) (g a) :=
  primrec_cDisj (primrec_cNeg hf) hg

theorem primrec_cBoxK {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => cBoxK (f a) :=
  primrec_cNeg (primrec_cDia (primrec_cNeg hf))

theorem primrec_cBoxN {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cBoxN (f a) (g a) :=
  Primrec.nat_iterate hf hg (primrec_cBoxK Primrec.snd).to₂

theorem primrec_cOrList {f : α → List (List ℕ)} (hf : Primrec f) :
    Primrec fun a => cOrList (f a) :=
  (Primrec.list_foldr hf (Primrec.const cBot)
    (primrec_cDisj (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

theorem primrec_cAndList {f : α → List (List ℕ)} (hf : Primrec f) :
    Primrec fun a => cAndList (f a) :=
  (Primrec.list_foldr hf (Primrec.const cTopK)
    (primrec_cAnd (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

theorem primrec_cAllWithin {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cAllWithin (f a) (g a) :=
  primrec_cAndList (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp hf (Primrec.const 1)))
    (primrec_cBoxN Primrec.snd (hg.comp Primrec.fst)).to₂)

theorem primrec_cAgree {f g : α → List ℕ} {h : α → ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => cAgree (f a) (g a) (h a) :=
  primrec_cDisj (primrec_cAllWithin hh (primrec_cImpl hf hg))
    (primrec_cAllWithin hh (primrec_cImpl hf (primrec_cNeg hg)))

theorem primrec_cBetaK {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cBetaK (f a) :=
  primrec_cAnd (primrec_cDiaIt hf (Primrec.const cTopK))
    (primrec_cNeg (primrec_cDiaIt (Primrec.nat_add.comp hf (Primrec.const 1))
      (Primrec.const cTopK)))

theorem primrec_cLower {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cLower (f a) :=
  primrec_cOrList (Primrec.list_map (Primrec.list_range.comp hf)
    (primrec_cDia (primrec_cBetaK Primrec.snd)).to₂)

theorem primrec_cTag {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cTag (f a) (g a) :=
  primrec_cAnd (primrec_cDiaIt (Primrec.nat_add.comp hf (Primrec.const 1)) (Primrec.const cTopK))
    (primrec_cAnd (primrec_cDia (primrec_cBetaK hg)) (primrec_cNeg (primrec_cLower hg)))

theorem primrec_cHub {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cHub (f a) :=
  primrec_cTag hf (Primrec.const 0)

theorem primrec_cTrack1 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cTrack1 (f a) :=
  primrec_cAnd (primrec_cTag hf (Primrec.const 1)) (primrec_cDia (primrec_cHub hf))

theorem primrec_cTrack2 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => cTrack2 (f a) :=
  primrec_cAnd (primrec_cTag hf (Primrec.const 2)) (primrec_cDia (primrec_cHub hf))

theorem primrec_cRecord {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cRecord (f a) (g a) :=
  primrec_cTag hf (Primrec.nat_add.comp hg (Primrec.const 3))

theorem primrec_cNum {f : α → List ℕ} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cNum (f a) (g a) :=
  Primrec.nat_iterate hg (primrec_cAnd hf (primrec_cNeg (primrec_cDia hf)))
    (primrec_cAnd (hf.comp Primrec.fst) (primrec_cDia Primrec.snd)).to₂

theorem primrec_cObs {f g : α → ℕ} {h k : α → List ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) (hk : Primrec k) : Primrec fun a => cObs (f a) (g a) (h a) (k a) :=
  primrec_cDia (primrec_cAnd (primrec_cRecord hf hg)
    (primrec_cAnd (primrec_cDia hh) (primrec_cDia hk)))

theorem primrec_cConfig {f : α → ℕ} {g : α → Config} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cConfig (f a) (g a) :=
  primrec_cObs hf (primrec_state.comp hg)
    (primrec_cNum (primrec_cTrack1 hf) (primrec_first.comp hg))
    (primrec_cNum (primrec_cTrack2 hf) (primrec_second.comp hg))

theorem primrec_cL1 {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cL1 (f a) (g a) :=
  primrec_cAnd (primrec_cTrack1 hf) hg

theorem primrec_cL2 {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cL2 (f a) (g a) :=
  primrec_cAnd (primrec_cTrack2 hf) hg

theorem primrec_cL1plus {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cL1plus (f a) (g a) :=
  primrec_cAnd (primrec_cTrack1 hf) (primrec_cDia (primrec_cL1 hf hg))

theorem primrec_cL2plus {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => cL2plus (f a) (g a) :=
  primrec_cAnd (primrec_cTrack2 hf) (primrec_cDia (primrec_cL2 hf hg))

/-- For a fixed action, the code of the rule of an instruction is primitive recursive in the
bound `M`, the two states and the code of `p`. -/
theorem primrec_cRule (act : Action) {M s t : α → ℕ} {p : α → List ℕ} (hM : Primrec M)
    (hs : Primrec s) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun a => cRule (M a) ⟨s a, t a, act⟩ (p a) := by
  have h0 : Primrec fun _ : α => (0 : ℕ) := Primrec.const 0
  cases act
  · exact primrec_cImpl (primrec_cObs hM hs (primrec_cL1 hM hp) (primrec_cL2 hM hp))
      (primrec_cObs hM ht (primrec_cL1plus hM hp) (primrec_cL2 hM hp))
  · exact primrec_cImpl (primrec_cObs hM hs (primrec_cL1plus hM hp) (primrec_cL2 hM hp))
      (primrec_cObs hM ht (primrec_cL1 hM hp) (primrec_cL2 hM hp))
  · exact primrec_cImpl
      (primrec_cObs hM hs (primrec_cNum (primrec_cTrack1 hM) h0) (primrec_cL2 hM hp))
      (primrec_cObs hM ht (primrec_cNum (primrec_cTrack1 hM) h0) (primrec_cL2 hM hp))
  · exact primrec_cImpl (primrec_cObs hM hs (primrec_cL1 hM hp) (primrec_cL2 hM hp))
      (primrec_cObs hM ht (primrec_cL1 hM hp) (primrec_cL2plus hM hp))
  · exact primrec_cImpl (primrec_cObs hM hs (primrec_cL1 hM hp) (primrec_cL2plus hM hp))
      (primrec_cObs hM ht (primrec_cL1 hM hp) (primrec_cL2 hM hp))
  · exact primrec_cImpl
      (primrec_cObs hM hs (primrec_cL1 hM hp) (primrec_cNum (primrec_cTrack2 hM) h0))
      (primrec_cObs hM ht (primrec_cL1 hM hp) (primrec_cNum (primrec_cTrack2 hM) h0))

theorem primrec_cCmdRules {M : α → ℕ} {p : α → List ℕ} (hM : Primrec M) (hp : Primrec p) :
    Primrec₂ fun a (e : ℕ × Command) => cCmdRules (M a) (p a) e := by
  have hM' : Primrec fun q : (α × (ℕ × Command)) × ℕ => M q.1.1 :=
    hM.comp (Primrec.fst.comp Primrec.fst)
  have hp' : Primrec fun q : (α × (ℕ × Command)) × ℕ => p q.1.1 :=
    hp.comp (Primrec.fst.comp Primrec.fst)
  have hs' : Primrec fun q : (α × (ℕ × Command)) × ℕ => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hM'' : Primrec fun q : (α × (ℕ × Command)) × (ℕ × ℕ) => M q.1.1 :=
    hM.comp (Primrec.fst.comp Primrec.fst)
  have hp'' : Primrec fun q : (α × (ℕ × Command)) × (ℕ × ℕ) => p q.1.1 :=
    hp.comp (Primrec.fst.comp Primrec.fst)
  have hs'' : Primrec fun q : (α × (ℕ × Command)) × (ℕ × ℕ) => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht'' : Primrec fun q : (α × (ℕ × Command)) × (ℕ × ℕ) => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hu'' : Primrec fun q : (α × (ℕ × Command)) × (ℕ × ℕ) => q.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hone : ∀ act : Action, Primrec fun q : (α × (ℕ × Command)) × ℕ =>
      [cRule (M q.1.1) ⟨q.1.2.1, q.2, act⟩ (p q.1.1)] := fun act =>
    Primrec.list_cons.comp (primrec_cRule act hM' hs' Primrec.snd hp') (Primrec.const [])
  have htwo : ∀ act act' : Action, Primrec fun q : (α × (ℕ × Command)) × (ℕ × ℕ) =>
      [cRule (M q.1.1) ⟨q.1.2.1, q.2.1, act⟩ (p q.1.1),
        cRule (M q.1.1) ⟨q.1.2.1, q.2.2, act'⟩ (p q.1.1)] := fun act act' =>
    Primrec.list_cons.comp (primrec_cRule act hM'' hs'' ht'' hp'')
      (Primrec.list_cons.comp (primrec_cRule act' hM'' hs'' hu'' hp'') (Primrec.const []))
  have key : Primrec fun q : α × (ℕ × Command) => cmdCases
      (fun t => [cRule (M q.1) ⟨q.2.1, t, .inc1⟩ (p q.1)])
      (fun t => [cRule (M q.1) ⟨q.2.1, t, .inc2⟩ (p q.1)])
      (fun t u => [cRule (M q.1) ⟨q.2.1, t, .dec1⟩ (p q.1),
        cRule (M q.1) ⟨q.2.1, u, .zero1⟩ (p q.1)])
      (fun t u => [cRule (M q.1) ⟨q.2.1, t, .dec2⟩ (p q.1),
        cRule (M q.1) ⟨q.2.1, u, .zero2⟩ (p q.1)]) [] q.2.2 :=
    primrec_cmdCases (α := α × (ℕ × Command)) (σ := List (List ℕ)) (c := fun q => q.2.2)
      (f₁ := fun q t => [cRule (M q.1) ⟨q.2.1, t, .inc1⟩ (p q.1)])
      (f₂ := fun q t => [cRule (M q.1) ⟨q.2.1, t, .inc2⟩ (p q.1)])
      (f₃ := fun q t u => [cRule (M q.1) ⟨q.2.1, t, .dec1⟩ (p q.1),
        cRule (M q.1) ⟨q.2.1, u, .zero1⟩ (p q.1)])
      (f₄ := fun q t u => [cRule (M q.1) ⟨q.2.1, t, .dec2⟩ (p q.1),
        cRule (M q.1) ⟨q.2.1, u, .zero2⟩ (p q.1)])
      (f₅ := fun _ => []) (Primrec.snd.comp Primrec.snd) (hone .inc1) (hone .inc2)
      (htwo .dec1 .zero1) (htwo .dec2 .zero2) (Primrec.const [])
  exact key.of_eq fun q => (cCmdRules_eq (M q.1) (p q.1) q.2).symm

theorem primrec_cmdMax : Primrec cmdMax := by
  have hs : Primrec fun r : (ℕ × Command) × ℕ => r.1.1 := Primrec.fst.comp Primrec.fst
  have hs' : Primrec fun r : (ℕ × Command) × (ℕ × ℕ) => r.1.1 := Primrec.fst.comp Primrec.fst
  have h₁ : Primrec fun r : (ℕ × Command) × ℕ => max (max r.1.1 r.2) 0 :=
    Primrec.nat_max.comp (Primrec.nat_max.comp hs Primrec.snd) (Primrec.const 0)
  have h₃ : Primrec fun r : (ℕ × Command) × (ℕ × ℕ) =>
      max (max r.1.1 r.2.1) (max (max r.1.1 r.2.2) 0) :=
    Primrec.nat_max.comp (Primrec.nat_max.comp hs' (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_max.comp (Primrec.nat_max.comp hs' (Primrec.snd.comp Primrec.snd))
        (Primrec.const 0))
  have key : Primrec fun e : ℕ × Command => cmdCases (fun t => max (max e.1 t) 0)
      (fun t => max (max e.1 t) 0) (fun t u => max (max e.1 t) (max (max e.1 u) 0))
      (fun t u => max (max e.1 t) (max (max e.1 u) 0)) 0 e.2 :=
    primrec_cmdCases (α := ℕ × Command) (σ := ℕ) (c := fun e => e.2)
      (f₁ := fun e t => max (max e.1 t) 0) (f₂ := fun e t => max (max e.1 t) 0)
      (f₃ := fun e t u => max (max e.1 t) (max (max e.1 u) 0))
      (f₄ := fun e t u => max (max e.1 t) (max (max e.1 u) 0)) (f₅ := fun _ => 0)
      Primrec.snd h₁ h₁ h₃ h₃ (Primrec.const 0)
  exact key.of_eq fun e => (cmdMax_eq e).symm

theorem primrec_cProgram_compile {M : α → ℕ} {P : α → SourceProgram} {p : α → List ℕ}
    (hM : Primrec M) (hP : Primrec P) (hp : Primrec p) :
    Primrec fun a => cProgram (M a) (compile (P a)) (p a) :=
  (primrec_cAndList (Primrec.list_flatMap hP (primrec_cCmdRules hM hp))).of_eq
    fun _ => (cProgram_compile _ _ _).symm

end Prim

/-! ### The reduction is primitive recursive -/

/-- The bound `typeCount` of the input, from the program of commands and the endpoints. -/
theorem primrec_typeCount_compile :
    Primrec fun x : SourceProgram × Config × Config => typeCount (compile x.1) x.2.1 x.2.2 := by
  have hmax : Primrec fun x : SourceProgram × Config × Config => programMax (compile x.1) :=
    (Primrec.list_foldr Primrec.fst (Primrec.const 0)
      (Primrec.nat_max.comp (primrec_cmdMax.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => (programMax_compile x.1).symm
  exact (Primrec.nat_add.comp (Primrec.nat_max.comp
    (Primrec.nat_max.comp (primrec_state.comp (Primrec.fst.comp Primrec.snd))
      (primrec_state.comp (Primrec.snd.comp Primrec.snd))) hmax) (Primrec.const 4)).of_eq
    fun _ => rfl

/-- The code of the one-variable input for a program of commands is primitive recursive. -/
theorem primrec_kcode_inputOne_compile :
    Primrec fun x : SourceProgram × Config × Config =>
      kcode (inputOne (compile x.1) x.2.1 x.2.2) := by
  have hM := primrec_typeCount_compile
  have ha : Primrec fun x : SourceProgram × Config × Config => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hb : Primrec fun x : SourceProgram × Config × Config => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hp : Primrec fun _ : SourceProgram × Config × Config => cVar0 := Primrec.const cVar0
  have h₄ : Primrec fun x : SourceProgram × Config × Config =>
      [cHub (typeCount (compile x.1) x.2.1 x.2.2),
        cConfig (typeCount (compile x.1) x.2.1 x.2.2) x.2.1,
        cProgram (typeCount (compile x.1) x.2.1 x.2.2) (compile x.1) cVar0,
        cAgree (cHub (typeCount (compile x.1) x.2.1 x.2.2)) cVar0 8] :=
    Primrec.list_cons.comp (primrec_cHub hM) (Primrec.list_cons.comp (primrec_cConfig hM ha)
      (Primrec.list_cons.comp (primrec_cProgram_compile hM Primrec.fst hp)
        (Primrec.list_cons.comp (primrec_cAgree (primrec_cHub hM) hp (Primrec.const 8))
          (Primrec.const []))))
  exact (primrec_cImpl (primrec_cAndList h₄) (primrec_cConfig hM hb)).of_eq
    fun _ => (kcode_inputOne _ _ _).symm

/-- The Gödel number of the translation of the one-variable input, for a program of commands,
is primitive recursive in the program and the endpoints. -/
theorem primrec_gnum_inputOne_compile :
    Primrec fun x : SourceProgram × Config × Config =>
      KUnif.gnum (toKUnif (inputOne (compile x.1) x.2.1 x.2.2)) :=
  (Primrec.encode.comp primrec_kcode_inputOne_compile).of_eq fun _ => rfl

/-- The same map is computable. -/
theorem computable_gnum_inputOne_compile :
    Computable fun x : SourceProgram × Config × Config =>
      KUnif.gnum (toKUnif (inputOne (compile x.1) x.2.1 x.2.2)) :=
  primrec_gnum_inputOne_compile.to_comp

end KCounter.Computability
