module

public import KMargins.Bridge
public import KMargins.Coding
public import KUnif.Numbering

/-!
# The reduction can be computed

`computable_gnum_reduction`: the map `M ↦ gnum (toKUnif (reduction M))` from two-counter machines
(coded as in `KMargins/Coding.lean`) to Gödel numbers of formulas of `KUnif` is computable; it is
even primitive recursive. The proof computes `toKUnif (reduction M)` from the raw form `M.raw` of
the machine (`toKUnif_reduction`, `redK`) and shows that this computation is primitive recursive,
with the `Primcodable` structure on `KUnif.Formula` of `KUnif/Numbering.lean`, whose encoding is
`KUnif.gnum`.
-/

@[expose] public section

set_option autoImplicit false

namespace KMargins
open Formula

/-! ### The translation of the four-modal formulas -/

/-- A four-modal formula, compiled to one box (`translate`) and translated into `KUnif`. -/
def trK (A : F) : KUnif.Formula := toKUnif (translate A)

/-- The translation of the box `□_r`. -/
def boxK (r : Role) (X : KUnif.Formula) : KUnif.Formula :=
  .box (.imp (toKUnif (tag (roleIndex r))) (.box (.imp (toKUnif (tag 0)) X)))

/-- The formula `clauseForm` with the numbers of the states as arguments. -/
def clauseFormNat (j d : ℕ) (l r : Action) : F :=
  .impl (Q j (pat false l.before p) (pat true r.before p))
    (Q d (pat false l.after p) (pat true r.after p))

/-- The translated clauses of the instruction with code `c` at the state `j`. -/
def rawClauses (j : ℕ) (c : ℕ × ℕ × ℕ) : List KUnif.Formula :=
  if c.1 = 0 then [trK (clauseFormNat j c.2.1 .inc .stay)]
  else if c.1 = 1 then [trK (clauseFormNat j c.2.1 .stay .inc)]
  else if c.1 = 2 then
    [trK (clauseFormNat j c.2.1 .dec .stay), trK (clauseFormNat j c.2.2 .zero .stay)]
  else if c.1 = 3 then
    [trK (clauseFormNat j c.2.1 .stay .dec), trK (clauseFormNat j c.2.2 .stay .zero)]
  else [trK (clauseFormNat j c.2.1 .stay .stay)]

theorem rawClauses_eq {n : ℕ} (j : Fin (n + 1)) (i : Instr (Fin (n + 1))) :
    (i.clauses.map (clauseForm Fin.val j)).map trK = rawClauses j.val i.raw := by
  cases i <;> rfl

/-- The translation of `allList`. -/
def allListK (l : List KUnif.Formula) : KUnif.Formula := l.foldr .and (trK top)

theorem trK_allList (As : List F) : trK (allList As) = allListK (As.map trK) := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg (KUnif.Formula.and (trK A)) ih

/-- The translation of `stateAx`, from the number `h` of the halting state and the codes `L` of
the instructions. -/
def stateK (h : ℕ) (L : List (ℕ × ℕ × ℕ)) (i : ℕ) : KUnif.Formula :=
  if i = h then trK top else allListK (rawClauses i ((L[i]?).getD (4, h, 0)))

theorem instr_raw (M : Machine) (j : M.State) :
    (M.instr j).raw = ((M.code.map Instr.raw)[j.val]?).getD (4, M.halt.val, 0) := by
  unfold Machine.instr
  rw [List.getElem?_map]
  cases M.code[j.val]? <;> rfl

theorem trK_stateAx (M : Machine) (j : M.State) :
    trK (stateAx M j) = stateK M.halt.val (M.code.map Instr.raw) j.val := by
  unfold stateAx stateK
  by_cases hj : j = M.halt
  · rw [ite_eq_left hj, ite_eq_left (congrArg Fin.val hj)]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (Fin.ext h)), trK_allList, rawClauses_eq,
      instr_raw]

/-- The translation of `bigAnd`. -/
def bigAndK : ℕ → (ℕ → KUnif.Formula) → KUnif.Formula
  | 0, _ => trK top
  | k + 1, f => .and (bigAndK k f) (f k)

theorem trK_bigAnd (k : ℕ) (f : ℕ → F) : trK (bigAnd k f) = bigAndK k fun i => trK (f i) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun X => KUnif.Formula.and X (trK (f k))) ih

theorem bigAndK_congr (k : ℕ) (f g : ℕ → KUnif.Formula) (h : ∀ i, i < k → f i = g i) :
    bigAndK k f = bigAndK k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg₂ KUnif.Formula.and (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h k (Nat.lt_succ_self k))

/-- The translation of `Ax M`, from the raw form of `M`. -/
def axK (x : RawMachine) : KUnif.Formula := bigAndK (x.1 + 1) (stateK x.2.2.1 x.2.2.2)

theorem trK_Ax (M : Machine) : trK (Ax M) = axK M.raw := by
  unfold Ax
  rw [trK_bigAnd]
  apply bigAndK_congr
  intro i hi
  rw [dite_eq_left hi]
  exact trK_stateAx M ⟨i, hi⟩

/-- The translation of the reduction instance, from the raw form of the machine. -/
def redK (x : RawMachine) : KUnif.Formula :=
  .imp (toKUnif (tag 0))
    (.imp
      (.and (trK H) (.and (trK (Q x.2.1 (E false 0) (E true 0)))
        (.and (KUnif.Formula.neg (trK (dia .g (AState x.2.2.1)))) (trK ret))))
      (.or (KUnif.Formula.neg (axK x)) (.or (trK (delta p)) (trK (delta z)))))

theorem toKUnif_reduction (M : Machine) : toKUnif (reduction M) = redK M.raw := by
  rw [redK, ← trK_Ax]
  rfl

/-! ### Primitive recursiveness -/

section Prim

open Primrec

theorem primrec_negK : Primrec KUnif.Formula.neg :=
  (KUnif.primrec_imp.comp Primrec.id (const KUnif.Formula.bot)).of_eq fun _ => rfl

theorem primrec_boxK (r : Role) : Primrec (boxK r) :=
  (KUnif.primrec_box.comp (KUnif.primrec_imp.comp (const _)
    (KUnif.primrec_box.comp (KUnif.primrec_imp.comp (const _) Primrec.id)))).of_eq fun _ => rfl

theorem primrec_trK_sort : Primrec fun n => trK (sort n) := by
  have hs : Primrec₂ fun (_ : ℕ) (X : KUnif.Formula) =>
      KUnif.Formula.and (trK (dia .s top)) (boxK .s X) :=
    (KUnif.primrec_and.comp (const _) ((primrec_boxK .s).comp snd)).to₂
  refine (Primrec.nat_iterate Primrec.id (const (trK (sort 0))) hs).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem primrec_trK_Q (X Y : F) : Primrec fun j => trK (Q j X Y) :=
  (primrec_negK.comp ((primrec_boxK .g).comp (primrec_negK.comp
    (KUnif.primrec_and.comp (primrec_trK_sort.comp (Primrec.nat_add.comp Primrec.id (const 3)))
      (const (trK (.conj (C false X) (C true Y)))))))).of_eq fun _ => rfl

theorem primrec_trK_goal : Primrec fun j => trK (dia .g (AState j)) :=
  (primrec_negK.comp ((primrec_boxK .g).comp (primrec_negK.comp
    (primrec_trK_sort.comp (Primrec.nat_add.comp Primrec.id (const 3)))))).of_eq fun _ => rfl

theorem primrec_clauseFormNat (l r : Action) :
    Primrec fun x : ℕ × ℕ => trK (clauseFormNat x.1 x.2 l r) :=
  (KUnif.primrec_imp.comp ((primrec_trK_Q _ _).comp fst)
    ((primrec_trK_Q _ _).comp snd)).of_eq fun _ => rfl

theorem primrec_rawClauses : Primrec fun x : ℕ × (ℕ × ℕ × ℕ) => rawClauses x.1 x.2 := by
  have hk : ∀ k : ℕ, PrimrecPred fun x : ℕ × (ℕ × ℕ × ℕ) => x.2.1 = k := fun k =>
    Primrec.eq.comp (fst.comp snd) (const k)
  have h1 : ∀ l r : Action,
      Primrec fun x : ℕ × (ℕ × ℕ × ℕ) => trK (clauseFormNat x.1 x.2.2.1 l r) :=
    fun l r => (primrec_clauseFormNat l r).comp (pair fst (fst.comp (snd.comp snd)))
  have h2 : ∀ l r : Action,
      Primrec fun x : ℕ × (ℕ × ℕ × ℕ) => trK (clauseFormNat x.1 x.2.2.2 l r) :=
    fun l r => (primrec_clauseFormNat l r).comp (pair fst (snd.comp (snd.comp snd)))
  have h := ite (hk 0) (list_cons.comp (h1 .inc .stay) (const []))
    (ite (hk 1) (list_cons.comp (h1 .stay .inc) (const []))
      (ite (hk 2) (list_cons.comp (h1 .dec .stay) (list_cons.comp (h2 .zero .stay) (const [])))
        (ite (hk 3) (list_cons.comp (h1 .stay .dec) (list_cons.comp (h2 .stay .zero) (const [])))
          (list_cons.comp (h1 .stay .stay) (const [])))))
  exact h.of_eq fun _ => rfl

theorem primrec_allListK {α : Type} [Primcodable α] {f : α → List KUnif.Formula}
    (hf : Primrec f) : Primrec fun a => allListK (f a) :=
  (list_foldr hf (const (trK top))
    (KUnif.primrec_and.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun _ => rfl

theorem primrec_bigAndK {α : Type} [Primcodable α] {k : α → ℕ} {f : α → ℕ → KUnif.Formula}
    (hk : Primrec k) (hf : Primrec₂ f) : Primrec fun a => bigAndK (k a) (f a) := by
  refine (nat_rec' hk (const (trK top))
    (KUnif.primrec_and.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂).of_eq fun a => ?_
  generalize k a = m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun X => KUnif.Formula.and X (f a m)) ih

theorem primrec_stateK : Primrec₂ fun (x : RawMachine) (i : ℕ) => stateK x.2.2.1 x.2.2.2 i := by
  have hh : Primrec fun y : RawMachine × ℕ => y.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hL : Primrec fun y : RawMachine × ℕ => y.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have hc : Primrec fun y : RawMachine × ℕ => (y.1.2.2.2[y.2]?).getD (4, y.1.2.2.1, 0) :=
    option_getD.comp (list_getElem?.comp hL snd) (pair (const 4) (pair hh (const 0)))
  exact (ite (Primrec.eq.comp snd hh) (const (trK top))
    (primrec_allListK (primrec_rawClauses.comp (pair snd hc)))).of_eq fun _ => rfl

theorem primrec_axK : Primrec axK :=
  primrec_bigAndK (Primrec.succ.comp fst) primrec_stateK

theorem primrec_redK : Primrec redK :=
  KUnif.primrec_imp.comp (const _)
    (KUnif.primrec_imp.comp
      (KUnif.primrec_and.comp (const _)
        (KUnif.primrec_and.comp ((primrec_trK_Q _ _).comp (fst.comp snd))
          (KUnif.primrec_and.comp
            (primrec_negK.comp (primrec_trK_goal.comp (fst.comp (snd.comp snd)))) (const _))))
      (KUnif.primrec_or.comp (primrec_negK.comp primrec_axK) (const _)))

end Prim

/-- The map `M ↦ toKUnif (reduction M)` is primitive recursive. -/
theorem primrec_toKUnif_reduction : Primrec fun M : Machine => toKUnif (reduction M) :=
  (primrec_redK.comp primrec_machine_raw).of_eq fun M => (toKUnif_reduction M).symm

/-- The map `M ↦ gnum (toKUnif (reduction M))` is computable. -/
theorem computable_gnum_reduction :
    Computable fun M : Machine => KUnif.gnum (toKUnif (reduction M)) :=
  (KUnif.primrec_gnum.comp primrec_toKUnif_reduction).to_comp

end KMargins
