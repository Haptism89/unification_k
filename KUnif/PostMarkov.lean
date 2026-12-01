module

public import KUnif.Presentation
public import Mathlib.Computability.Halting
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Basic.Finite.Sum

/-!
# The theorem of Markov and Post (Theorem 2.5)

There is a finite presentation whose word problem is undecidable (`markov_post`). The proof
derives it from Mathlib's undecidability of the halting problem (`ComputablePred.halting_problem`),
in the style of Post:

* a `TM0` machine with finitely many tape letters and states that halts on the standard input
  of `n` iff the `n`-th partial recursive code halts on `0` (`partrec_concrete_tm0`, built from
  Mathlib's simulation of partial recursive functions by Turing machines);
* the Thue system of a `TM0` machine, acting on configuration words `⟨L⟩ u [q] v ⟨R⟩`
  (`rules`), with Post's lemma: on configuration words, equivalence to the final word
  `⟨L⟩[H']⟨R⟩` implies forward reachability (`reach_of_wordEq`), because forward rewriting is
  deterministic;
* the machine halts on `l` iff the initial word of `l` is equivalent to the final word
  (`halts_iff_wordEq`).
-/

@[expose] public section

namespace KUnif

namespace PostMarkov

open Relation

/-! ### A Turing machine for a partial recursive function

Mathlib's chain of simulations from partial recursive functions to `TM2` (`PartrecToTM2`), from
`TM2` to `TM1` (`TM2to1`) and from `TM1` to `TM0` (`TM1to0`) gives one `TM0` machine with finitely
many tape letters and a finite set of reachable states that halts on the standard input of `n`
iff a given unary partial recursive function is defined at `n`. -/

section Machine

open Turing Turing.PartrecToTM2

/-- A unary partial recursive function is computed by a program of Mathlib's list machine
model `Turing.ToPartrec.Code`. -/
theorem unary_partrec_program (f : ℕ →. ℕ) (hf : Partrec f) :
    ∃ c : Turing.ToPartrec.Code, ∀ n, (c.eval [n]).Dom ↔ (f n).Dom := by
  have h : Partrec (fun v : List.Vector ℕ 1 => f (v.get 0)) :=
    hf.comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0)).to_comp
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.of_part h)
  refine ⟨c, ?_⟩
  intro n
  have he := hc (List.Vector.cons n List.Vector.nil)
  change c.eval [n] = pure <$> f n at he
  rw [he]
  rfl

/-- The stacks, stack symbols and states of the `TM2` machine `PartrecToTM2.tr`. -/
abbrev StdStack := PartrecToTM2.K'
abbrev StdSymbol := PartrecToTM2.Γ'
abbrev StdControl := PartrecToTM2.Λ'
abbrev StdΓ : StdStack → Type := fun _ => StdSymbol

theorem nat_bits_zero : (0 : ℕ).bits = [] := by
  unfold Nat.bits
  rw [Nat.binaryRec_zero]

theorem nat_bits_nonzero (n : ℕ) (hn : n ≠ 0) : n.bits = n.bodd :: n.div2.bits := by
  have h : n.div2 = 0 → n.bodd = true := by
    intro hd
    cases hb : n.bodd
    · have he := Nat.bit_bodd_div2 n
      rw [hd, hb] at he
      exact (hn he.symm).elim
    · rfl
  have he := Nat.bits_append_bit n.div2 n.bodd h
  rwa [Nat.bit_bodd_div2] at he

/-- One step of the course-of-values recursion for `Nat.bits`. -/
def bitsHistoryStep (xs : List (List Bool)) : Option (List Bool) :=
  some (if xs.length = 0 then [] else xs.length.bodd :: xs.getD xs.length.div2 [])

theorem bits_history_step_primrec : Primrec bitsHistoryStep := by
  have hl : Primrec (fun xs : List (List Bool) => xs.length) := Primrec.list_length
  have hb := Primrec.nat_bodd.comp hl
  have hd := Primrec.nat_div2.comp hl
  exact Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp hl (Primrec.const 0))
    (Primrec.const [])
    (Primrec.list_cons.comp hb ((Primrec.list_getD ([] : List Bool)).comp Primrec.id hd)))

/-- The binary digits of a number are primitive recursive. -/
theorem nat_bits_primrec : Primrec Nat.bits := by
  have h : Primrec₂ (fun (_ : Unit) (n : ℕ) => n.bits) := by
    apply Primrec.nat_strong_rec _ (bits_history_step_primrec.comp₂ Primrec₂.right)
    intro a n
    unfold bitsHistoryStep
    simp only [List.length_map, List.length_range]
    by_cases hn : n = 0
    · subst n
      simp
    · rw [ite_eq_right hn, nat_bits_nonzero n hn]
      have hd : n.div2 < n := by rw [Nat.div2_val]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range] <;> simp [hd]
  exact h.comp (Primrec.const ()) Primrec.id

/-- The stack symbol of a binary digit. -/
def bitSymbol (b : Bool) : Γ' := if b then .bit1 else .bit0

theorem posnum_bits (p : PosNum) : trPosNum p = ((p : ℕ).bits).map bitSymbol := by
  induction p with
  | one =>
    change [.bit1] = ((Nat.bit true 0).bits).map bitSymbol
    rw [Nat.bits_append_bit _ _ (by simp), nat_bits_zero]
    rfl
  | bit0 p ih =>
    have he : (p.bit0 : ℕ) = Nat.bit false (p : ℕ) := by
      rw [PosNum.cast_bit0, Nat.bit_val]; simp; omega
    rw [he, Nat.bits_append_bit _ _ (fun h => (Nat.ne_of_gt (PosNum.to_nat_pos p) h).elim)]
    simp only [trPosNum, List.map_cons, bitSymbol, ih]
    rfl
  | bit1 p ih =>
    have he : (p.bit1 : ℕ) = Nat.bit true (p : ℕ) := by
      rw [PosNum.cast_bit1, Nat.bit_val]; simp; omega
    rw [he, Nat.bits_append_bit _ _ (by simp)]
    simp only [trPosNum, List.map_cons, bitSymbol, ih]
    rfl

theorem num_bits (p : Num) : trNum p = ((p : ℕ).bits).map bitSymbol := by
  cases p with
  | zero => simp [trNum, Num.cast_zero']
  | pos p => exact posnum_bits p

theorem trNat_bits (n : ℕ) : trNat n = n.bits.map bitSymbol := by
  unfold trNat
  rw [num_bits, Num.to_of_nat]

/-- The tape letters of the `TM1` and `TM0` machines obtained from `PartrecToTM2.tr`. -/
abbrev StdTapeAlphabet := TM2to1.Γ' StdStack StdΓ

/-- The tape letter carrying the symbol `a` on the main stack. -/
def standardTapeSymbol (mark : Bool) (a : StdSymbol) : StdTapeAlphabet :=
  (mark,
    Function.update (fun _ : StdStack => (none : Option StdSymbol)) PartrecToTM2.K'.main (some a))

/-- The standard input of `n`: the tape holding the list `[n]` on the main stack. -/
def standardTapeInput (n : ℕ) : List StdTapeAlphabet :=
  TM2to1.trInit (Γ := StdΓ) PartrecToTM2.K'.main (PartrecToTM2.trList [n])

theorem standard_tape_word (n : ℕ) :
    standardTapeInput n = standardTapeSymbol true .cons ::
      n.bits.reverse.map (fun b => standardTapeSymbol false (bitSymbol b)) := by
  have hl : PartrecToTM2.trList [n] = PartrecToTM2.trNat n ++ [.cons] := by
    rw [PartrecToTM2.trList.eq_def]
    rfl
  unfold standardTapeInput TM2to1.trInit
  rw [hl, trNat_bits, List.reverse_append, List.reverse_singleton, ← List.map_reverse,
    List.singleton_append]
  change standardTapeSymbol true .cons ::
    (n.bits.reverse.map bitSymbol).map (standardTapeSymbol false) = _
  rw [List.map_map]
  rfl

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A `TM0` machine with the finite tape alphabet `StdTapeAlphabet` and a finite set `S` of
reachable states halts on the standard input of `n` iff the unary partial recursive function
`f` is defined at `n`. -/
theorem partrec_concrete_tm0 (f : ℕ →. ℕ) (hf : Partrec f) :
    ∃ (Q : Type) (iq : Inhabited Q) (M : @TM0.Machine StdTapeAlphabet Q iq) (S : Finset Q),
      @TM0.Supports StdTapeAlphabet Q iq M (↑S : Set Q) ∧
      ∀ n, (@TM0.eval StdTapeAlphabet Q iq inferInstance M (standardTapeInput n)).Dom ↔
        (f n).Dom := by
  obtain ⟨c, hc⟩ := unary_partrec_program f hf
  let : Inhabited StdControl := ⟨PartrecToTM2.trNormal c .halt⟩
  let S := PartrecToTM2.codeSupp c .halt
  have hS : TM2.Supports PartrecToTM2.tr S := by
    refine ⟨?_, PartrecToTM2.codeSupp_supports (by exact Finset.Subset.rfl)⟩
    exact PartrecToTM2.codeSupp_self c .halt (PartrecToTM2.trStmts₁_self _)
  let m1 := TM2to1.tr PartrecToTM2.tr
  let m0 := TM1to0.tr m1
  have hS1 := TM2to1.tr_supports PartrecToTM2.tr hS
  have hS0 := TM1to0.tr_supports m1 hS1
  refine ⟨TM1to0.Λ' m1, inferInstance, m0, TM1to0.trStmts m1 (TM2to1.trSupp PartrecToTM2.tr S),
    hS0, ?_⟩
  intro n
  have hi : TM2.init (Γ := StdΓ) (Λ := StdControl) (σ := Option StdSymbol)
      PartrecToTM2.K'.main (PartrecToTM2.trList [n]) = PartrecToTM2.init c [n] := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  have h2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom ↔
      (c.eval [n]).Dom := by
    unfold TM2.eval
    rw [hi]
    change (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c [n])).Dom ↔ _
    rw [PartrecToTM2.tr_eval]
    rfl
  change (TM0.eval m0 (standardTapeInput n)).Dom ↔ _
  rw [TM1to0.tr_eval m1]
  exact (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [n])).trans
    (h2.trans (hc n))

end Machine

/-! ### Words with one special letter -/

/-- A word with one special letter `s` and no special letter elsewhere in the second word
splits uniquely around it. -/
theorem append_cons_unique {α : Type*} {sp : α → Prop} {s t : α} (hs : sp s) :
    ∀ {A B C D : List α}, (∀ x ∈ C, ¬ sp x) → (∀ x ∈ D, ¬ sp x) →
      A ++ s :: B = C ++ t :: D → A = C ∧ s = t ∧ B = D
  | [], B, [], D, _, _, h => by simpa using h
  | [], B, c :: C, D, hC, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ hs) (hC c (by simp))
  | a :: A, B, [], D, _, hD, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd hs (hD s (by rw [← h.2]; simp))
  | a :: A, B, c :: C, D, hC, hD, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := append_cons_unique hs (fun x hx => hC x (by simp [hx])) hD h.2
    exact ⟨by rw [h.1, h1], h2, h3⟩

/-- For a deterministic transition function: if `z'` reaches a final state `F` and its unique
successor is `z`, then `z` reaches `F`. -/
theorem reach_of_next {σ : Type*} {next : σ → Option σ} {z' z F : σ}
    (h : ReflTransGen (fun a b => next a = some b) z' F) (hz : next z' = some z)
    (hF : next F = none) : ReflTransGen (fun a b => next a = some b) z F := by
  rcases h.cases_head with rfl | ⟨w, hw, hwF⟩
  · rw [hF] at hz
    cases hz
  · rw [hz] at hw
    cases hw
    exact hwF

/-! ### Configuration words -/

/-- The letters of the simulation: tape letters, machine states, two halting letters and the
two end markers. -/
inductive Sym (Γ σ : Type) where
  | tape (a : Γ)
  | st (q : σ)
  | hlt
  | hlt'
  | lm
  | rm

variable {Γ σ : Type}

/-- The special letters: machine states and the two halting letters. -/
def Sym.Special : Sym Γ σ → Prop
  | .st _ => True
  | .hlt => True
  | .hlt' => True
  | _ => False

/-- All letters of `l` are tape letters. -/
def TapeOnly (l : List (Sym Γ σ)) : Prop := ∀ x ∈ l, ∃ a, x = Sym.tape a

/-- `L` is a tape word followed by the marker `m`. -/
def Shaped (m : Sym Γ σ) (L : List (Sym Γ σ)) : Prop := ∃ u, TapeOnly u ∧ L = u ++ [m]

/-- Two sides of a rule agree on the marker `m`: both are tape words, or both are tape words
followed by `m`. -/
def Compat (m : Sym Γ σ) (l r : List (Sym Γ σ)) : Prop :=
  (TapeOnly l ∧ TapeOnly r) ∨ (Shaped m l ∧ Shaped m r)

/-- A word around one letter: the left part (nearest letter first), the letter, the right
part. -/
structure Zip (Γ σ : Type) where
  L : List (Sym Γ σ)
  s : Sym Γ σ
  R : List (Sym Γ σ)

/-- The word `L.reverse ++ s :: R`. -/
def Zip.word (z : Zip Γ σ) : List (Sym Γ σ) := z.L.reverse ++ z.s :: z.R

/-- Configuration words `⟨L⟩ u s v ⟨R⟩`. -/
def Config (z : Zip Γ σ) : Prop := Shaped .lm z.L ∧ z.s.Special ∧ Shaped .rm z.R

/-- A rule `inL.reverse ++ inS :: inR → outL.reverse ++ outS :: outR`. -/
structure ZRule (Γ σ : Type) where
  inL : List (Sym Γ σ)
  inS : Sym Γ σ
  inR : List (Sym Γ σ)
  outL : List (Sym Γ σ)
  outS : Sym Γ σ
  outR : List (Sym Γ σ)

/-- The left-hand side of `r` in the context `L₀, R₀`. -/
def ZRule.src (r : ZRule Γ σ) (L₀ R₀ : List (Sym Γ σ)) : Zip Γ σ :=
  ⟨r.inL ++ L₀, r.inS, r.inR ++ R₀⟩

/-- The right-hand side of `r` in the context `L₀, R₀`. -/
def ZRule.tgt (r : ZRule Γ σ) (L₀ R₀ : List (Sym Γ σ)) : Zip Γ σ :=
  ⟨r.outL ++ L₀, r.outS, r.outR ++ R₀⟩

/-- The rule as a pair of words. -/
def ZRule.toPair (r : ZRule Γ σ) : List (Sym Γ σ) × List (Sym Γ σ) :=
  (r.inL.reverse ++ r.inS :: r.inR, r.outL.reverse ++ r.outS :: r.outR)

/-- The inverse rule. -/
def ZRule.swap (r : ZRule Γ σ) : ZRule Γ σ := ⟨r.outL, r.outS, r.outR, r.inL, r.inS, r.inR⟩

/-- The rule keeps the end markers in place and rewrites a special letter to a special
letter. -/
def ZRule.WF (r : ZRule Γ σ) : Prop :=
  Compat .lm r.inL r.outL ∧ Compat .rm r.inR r.outR ∧ r.inS.Special ∧ r.outS.Special

theorem ZRule.WF.swap {r : ZRule Γ σ} (h : r.WF) : r.swap.WF :=
  ⟨h.1.imp And.symm And.symm, h.2.1.imp And.symm And.symm, h.2.2.2, h.2.2.1⟩

theorem map_swap_toPair (rs : List (ZRule Γ σ)) :
    (rs.map ZRule.toPair).map Prod.swap = (rs.map ZRule.swap).map ZRule.toPair := by
  simp only [List.map_map]
  rfl

theorem shaped_transfer {m : Sym Γ σ} (hm : ∀ a, m ≠ .tape a) {l r L₀ : List (Sym Γ σ)}
    (hc : Compat m l r) (h : Shaped m (l ++ L₀)) : Shaped m (r ++ L₀) := by
  obtain ⟨u, hu, hlu⟩ := h
  rcases hc with ⟨hl, hr⟩ | ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  · rcases List.append_eq_append_iff.1 hlu with ⟨a', rfl, rfl⟩ | ⟨c', rfl, hc'⟩
    · refine ⟨r ++ a', ?_, by simp⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hr x hx
      · exact hu x (List.mem_append_right _ hx)
    · rcases List.cons_eq_append_iff.1 hc' with ⟨rfl, rfl⟩ | ⟨as', rfl, _⟩
      · exact ⟨r, hr, by simp⟩
      · exfalso
        obtain ⟨x, hx⟩ := hl m (by simp)
        exact hm x hx
  · rcases List.eq_nil_or_concat' L₀ with rfl | ⟨L₁, x, rfl⟩
    · exact ⟨b, hb, by simp⟩
    · exfalso
      have h1 : a ++ [m] ++ L₁ ++ [x] = u ++ [m] := by
        rw [List.append_assoc (a ++ [m])]
        exact hlu
      have h2 := List.append_inj' h1 rfl
      obtain ⟨y, hy⟩ := hu m (by rw [← h2.1]; simp)
      exact hm y hy

theorem not_special_of_shaped {m : Sym Γ σ} (hm : ¬ m.Special) {L : List (Sym Γ σ)}
    (h : Shaped m L) : ∀ x ∈ L, ¬ x.Special := by
  obtain ⟨u, hu, rfl⟩ := h
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨a, rfl⟩ := hu x hx
    exact id
  · rw [List.mem_singleton.1 hx]
    exact hm

theorem Config.left_free {z : Zip Γ σ} (h : Config z) : ∀ x ∈ z.L.reverse, ¬ x.Special :=
  fun x hx => not_special_of_shaped id h.1 x (List.mem_reverse.1 hx)

theorem Config.right_free {z : Zip Γ σ} (h : Config z) : ∀ x ∈ z.R, ¬ x.Special :=
  not_special_of_shaped id h.2.2

theorem word_inj {z₁ z₂ : Zip Γ σ} (h₁ : Config z₁) (h₂ : Config z₂) (h : z₁.word = z₂.word) :
    z₁ = z₂ := by
  obtain ⟨hL, hs, hR⟩ := append_cons_unique (sp := Sym.Special) h₁.2.1 h₂.left_free
    h₂.right_free h
  rcases z₁ with ⟨L₁, s₁, R₁⟩
  rcases z₂ with ⟨L₂, s₂, R₂⟩
  simp only [List.reverse_inj] at hL
  simp only at hs hR
  subst hL hs hR
  rfl

theorem config_tgt {r : ZRule Γ σ} (hr : r.WF) {L₀ R₀ : List (Sym Γ σ)}
    (h : Config (r.src L₀ R₀)) : Config (r.tgt L₀ R₀) :=
  ⟨shaped_transfer (fun _ h => by cases h) hr.1 h.1, hr.2.2.2,
    shaped_transfer (fun _ h => by cases h) hr.2.1 h.2.2⟩

/-- A step from a configuration word is an application of a rule around its special
letter. -/
theorem decompose {rs : List (ZRule Γ σ)} (hwf : ∀ r ∈ rs, r.WF) {z : Zip Γ σ}
    (hz : Config z) {y : List (Sym Γ σ)} (h : Step (rs.map ZRule.toPair) z.word y) :
    ∃ r ∈ rs, ∃ L₀ R₀, z = r.src L₀ R₀ ∧ y = (r.tgt L₀ R₀).word := by
  obtain ⟨α, β, e, he, hx, rfl⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
  have hx' : (α ++ r.inL.reverse) ++ r.inS :: (r.inR ++ β) = z.L.reverse ++ z.s :: z.R := by
    have := hx.symm
    simp only [Zip.word, ZRule.toPair, List.append_assoc, List.cons_append] at this ⊢
    exact this
  obtain ⟨h1, h2, h3⟩ := append_cons_unique (hwf r hr).2.2.1 hz.left_free hz.right_free hx'
  refine ⟨r, hr, α.reverse, β, ?_, ?_⟩
  · have hL : z.L = r.inL ++ α.reverse := by
      have := congrArg List.reverse h1
      simpa using this.symm
    rcases z with ⟨L, s, R⟩
    simp only at hL h2 h3
    simp [ZRule.src, hL, h2, h3]
  · simp [ZRule.tgt, Zip.word, ZRule.toPair]

/-- Rewriting by a transition function. -/
def NStep (next : Zip Γ σ → Option (Zip Γ σ)) (z z' : Zip Γ σ) : Prop := next z = some z'

/-- Forward reachability gives equivalence (`WordEq`), when each transition is a rule
application. -/
theorem wordEq_of_reach {rs : List (ZRule Γ σ)} {next : Zip Γ σ → Option (Zip Γ σ)}
    (hstep : ∀ z z', next z = some z' → ∃ r ∈ rs, ∃ L₀ R₀, z = r.src L₀ R₀ ∧ z' = r.tgt L₀ R₀)
    {z z' : Zip Γ σ} (h : ReflTransGen (NStep next) z z') :
    WordEq (rs.map ZRule.toPair) z.word z'.word := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨r, hr, L₀, R₀, rfl, rfl⟩ := hstep _ _ hbc
    refine ih.tail (Or.inl ⟨L₀.reverse, R₀, r.toPair, List.mem_map_of_mem hr, ?_, ?_⟩)
    · simp [ZRule.src, Zip.word, ZRule.toPair]
    · simp [ZRule.tgt, Zip.word, ZRule.toPair]

/-- Post's lemma: on configuration words, equivalence to an irreducible configuration
word `F` implies forward reachability of `F`, when the rules are well formed and forward
rewriting is the deterministic transition function `next`. -/
theorem reach_of_wordEq {rs : List (ZRule Γ σ)} {next : Zip Γ σ → Option (Zip Γ σ)}
    (hwf : ∀ r ∈ rs, r.WF)
    (hnext : ∀ r ∈ rs, ∀ L₀ R₀, next (r.src L₀ R₀) = some (r.tgt L₀ R₀))
    {F : Zip Γ σ} (hF : Config F) (hFn : next F = none) {x y : List (Sym Γ σ)}
    (h : WordEq (rs.map ZRule.toPair) x y) (hy : y = F.word) :
    ∀ z, Config z → x = z.word → ReflTransGen (NStep next) z F := by
  have hwf' : ∀ r ∈ rs.map ZRule.swap, r.WF := by
    intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact (hwf r hr).swap
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro z hz hx
    rw [word_inj hz hF (hx.symm.trans hy)]
  | head hxx' _ ih =>
    intro z hz hx
    subst hx
    rcases hxx' with h1 | h1
    · obtain ⟨r, hr, L₀, R₀, rfl, rfl⟩ := decompose hwf hz h1
      exact ReflTransGen.head (hnext r hr L₀ R₀) (ih _ (config_tgt (hwf r hr) hz) rfl)
    · have h2 := step_swap h1
      rw [map_swap_toPair] at h2
      obtain ⟨r', hr', L₀, R₀, hzeq, rfl⟩ := decompose hwf' hz h2
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      have hc : Config (r.src L₀ R₀) := config_tgt (hwf r hr).swap (hzeq ▸ hz)
      have hreach := ih (r.src L₀ R₀) hc rfl
      exact reach_of_next hreach (by rw [hzeq]; exact hnext r hr L₀ R₀) hFn

end PostMarkov

/-! ### The Thue system of a `TM0` machine -/

namespace PostMarkov

open Relation Turing StateTransition

variable {Γ σ : Type} [Inhabited Γ] [Inhabited σ] (M : TM0.Machine Γ σ)

/-- The transition from a state letter `[q]` followed by the tape letter `a`. -/
def stateStep (L : List (Sym Γ σ)) (q : σ) (a : Γ) (R : List (Sym Γ σ)) :
    Option (Zip Γ σ) :=
  match M q a with
  | none => some ⟨L, .hlt, .tape a :: R⟩
  | some (q', .write b) => some ⟨L, .st q', .tape b :: R⟩
  | some (q', .move .right) => some ⟨.tape a :: L, .st q', R⟩
  | some (q', .move .left) =>
    match L with
    | .tape c :: L' => some ⟨L', .st q', .tape c :: .tape a :: R⟩
    | .lm :: L' => some ⟨.lm :: L', .st q', .tape default :: .tape a :: R⟩
    | _ => none

/-- The deterministic forward rewriting of configuration words. -/
def next : Zip Γ σ → Option (Zip Γ σ)
  | ⟨L, .st q, .tape a :: R⟩ => stateStep M L q a R
  | ⟨L, .st q, .rm :: R⟩ => some ⟨L, .st q, .tape default :: .rm :: R⟩
  | ⟨L, .hlt, .tape _ :: R⟩ => some ⟨L, .hlt, R⟩
  | ⟨L, .hlt, .rm :: R⟩ => some ⟨L, .hlt', .rm :: R⟩
  | ⟨.tape _ :: L, .hlt', R⟩ => some ⟨L, .hlt', R⟩
  | _ => none

/-- The final word `⟨L⟩[H']⟨R⟩`. -/
def finalZ : Zip Γ σ := ⟨[.lm], .hlt', [.rm]⟩

/-- The initial word `⟨L⟩[q₀] l ⟨R⟩`. -/
def initZ (l : List Γ) : Zip Γ σ := ⟨[.lm], .st default, l.map .tape ++ [.rm]⟩

omit [Inhabited Γ] [Inhabited σ] in
theorem tapeOnly_map (u : List Γ) : TapeOnly (u.map (Sym.tape (σ := σ))) := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨a, rfl⟩

omit [Inhabited Γ] [Inhabited σ] in
theorem config_finalZ : Config (finalZ : Zip Γ σ) :=
  ⟨⟨[], tapeOnly_map [], rfl⟩, trivial, ⟨[], tapeOnly_map [], rfl⟩⟩

theorem next_finalZ : next M finalZ = none := rfl

omit [Inhabited Γ] in
theorem config_initZ (l : List Γ) : Config (initZ l : Zip Γ σ) :=
  ⟨⟨[], tapeOnly_map [], rfl⟩, trivial, ⟨_, tapeOnly_map l, rfl⟩⟩

/-! ### The rules -/

/-- The list of all elements of a finite type. -/
noncomputable def allOf (α : Type) [Fintype α] : List α := (Finset.univ : Finset α).toList

theorem mem_allOf {α : Type} [Fintype α] (a : α) : a ∈ allOf α := by simp [allOf]

variable [Fintype Γ] [Fintype σ]

/-- The rules for the state `q` reading `a`. -/
noncomputable def rulesAt (q : σ) (a : Γ) : List (ZRule Γ σ) :=
  match M q a with
  | none => [⟨[], .st q, [.tape a], [], .hlt, [.tape a]⟩]
  | some (q', .write b) => [⟨[], .st q, [.tape a], [], .st q', [.tape b]⟩]
  | some (q', .move .right) => [⟨[], .st q, [.tape a], [.tape a], .st q', []⟩]
  | some (q', .move .left) =>
    ⟨[.lm], .st q, [.tape a], [.lm], .st q', [.tape default, .tape a]⟩ ::
      (allOf Γ).map fun c => ⟨[.tape c], .st q, [.tape a], [], .st q', [.tape c, .tape a]⟩

/-- `[q]⟨R⟩ → [q]▢⟨R⟩`. -/
def extendRule (q : σ) : ZRule Γ σ := ⟨[], .st q, [.rm], [], .st q, [.tape default, .rm]⟩

/-- `[H]c → [H]`. -/
def eraseRule (c : Γ) : ZRule Γ σ := ⟨[], .hlt, [.tape c], [], .hlt, []⟩

/-- `[H]⟨R⟩ → [H']⟨R⟩`. -/
def switchRule : ZRule Γ σ := ⟨[], .hlt, [.rm], [], .hlt', [.rm]⟩

/-- `c[H'] → [H']`. -/
def eraseLeftRule (c : Γ) : ZRule Γ σ := ⟨[.tape c], .hlt', [], [], .hlt', []⟩

/-- All rules of the Thue system of `M`. -/
noncomputable def rules : List (ZRule Γ σ) :=
  (allOf σ).flatMap (fun q => extendRule q :: (allOf Γ).flatMap (rulesAt M q)) ++
    switchRule :: (allOf Γ).flatMap fun c => [eraseRule c, eraseLeftRule c]

theorem mem_rules_of_at (q : σ) (a : Γ) {r : ZRule Γ σ} (h : r ∈ rulesAt M q a) :
    r ∈ rules M :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨q, mem_allOf q,
    List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, mem_allOf a, h⟩)⟩)

theorem extendRule_mem (q : σ) : (extendRule q : ZRule Γ σ) ∈ rules M :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨q, mem_allOf q, List.mem_cons_self⟩)

theorem switchRule_mem : (switchRule : ZRule Γ σ) ∈ rules M :=
  List.mem_append_right _ List.mem_cons_self

theorem eraseRule_mem (c : Γ) : (eraseRule c : ZRule Γ σ) ∈ rules M :=
  List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨c, mem_allOf c, by simp⟩))

theorem eraseLeftRule_mem (c : Γ) : (eraseLeftRule c : ZRule Γ σ) ∈ rules M :=
  List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨c, mem_allOf c, by simp⟩))

/-- A rule is well formed and agrees with `next`. -/
def Good (r : ZRule Γ σ) : Prop :=
  r.WF ∧ ∀ L₀ R₀, next M (r.src L₀ R₀) = some (r.tgt L₀ R₀)

omit [Inhabited Γ] [Inhabited σ] [Fintype Γ] [Fintype σ] in
theorem tapeOnly_nil : TapeOnly ([] : List (Sym Γ σ)) := by simp [TapeOnly]

omit [Inhabited Γ] [Inhabited σ] [Fintype Γ] [Fintype σ] in
theorem tapeOnly_one (a : Γ) : TapeOnly [(Sym.tape a : Sym Γ σ)] := by simp [TapeOnly]

omit [Inhabited Γ] [Inhabited σ] [Fintype Γ] [Fintype σ] in
theorem tapeOnly_two (a b : Γ) : TapeOnly [(Sym.tape a : Sym Γ σ), Sym.tape b] := by
  simp [TapeOnly]

omit [Fintype σ] in
theorem good_rulesAt (q : σ) (a : Γ) : ∀ r ∈ rulesAt M q a, Good M r := by
  intro r hr
  unfold rulesAt at hr
  cases hM : M q a with
  | none =>
    rw [hM] at hr
    simp only [List.mem_singleton] at hr
    subst hr
    refine ⟨⟨Or.inl ⟨tapeOnly_nil, tapeOnly_nil⟩, Or.inl ⟨tapeOnly_one a, tapeOnly_one a⟩,
      trivial, trivial⟩, fun L₀ R₀ => ?_⟩
    simp [ZRule.src, ZRule.tgt, next, stateStep, hM]
  | some p =>
    obtain ⟨q', s⟩ := p
    cases s with
    | write b =>
      rw [hM] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      refine ⟨⟨Or.inl ⟨tapeOnly_nil, tapeOnly_nil⟩, Or.inl ⟨tapeOnly_one a, tapeOnly_one b⟩,
        trivial, trivial⟩, fun L₀ R₀ => ?_⟩
      simp [ZRule.src, ZRule.tgt, next, stateStep, hM]
    | move d =>
      cases d with
      | right =>
        rw [hM] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        refine ⟨⟨Or.inl ⟨tapeOnly_nil, tapeOnly_one a⟩, Or.inl ⟨tapeOnly_one a, tapeOnly_nil⟩,
          trivial, trivial⟩, fun L₀ R₀ => ?_⟩
        simp [ZRule.src, ZRule.tgt, next, stateStep, hM]
      | left =>
        rw [hM] at hr
        simp only [List.mem_cons, List.mem_map] at hr
        rcases hr with rfl | ⟨c, -, rfl⟩
        · refine ⟨⟨Or.inr ⟨⟨[], tapeOnly_nil, rfl⟩, ⟨[], tapeOnly_nil, rfl⟩⟩,
            Or.inl ⟨tapeOnly_one a, tapeOnly_two default a⟩, trivial, trivial⟩,
            fun L₀ R₀ => ?_⟩
          simp [ZRule.src, ZRule.tgt, next, stateStep, hM]
        · refine ⟨⟨Or.inl ⟨tapeOnly_one c, tapeOnly_nil⟩,
            Or.inl ⟨tapeOnly_one a, tapeOnly_two c a⟩, trivial, trivial⟩, fun L₀ R₀ => ?_⟩
          simp [ZRule.src, ZRule.tgt, next, stateStep, hM]

theorem good_rules : ∀ r ∈ rules M, Good M r := by
  intro r hr
  simp only [rules, List.mem_append, List.mem_flatMap, List.mem_cons] at hr
  rcases hr with ⟨q, -, rfl | ⟨a, -, hr⟩⟩ | rfl | ⟨c, -, hr⟩
  · refine ⟨⟨Or.inl ⟨tapeOnly_nil, tapeOnly_nil⟩,
      Or.inr ⟨⟨[], tapeOnly_nil, rfl⟩, ⟨[.tape default], tapeOnly_one default, rfl⟩⟩,
      trivial, trivial⟩, fun L₀ R₀ => ?_⟩
    simp [extendRule, ZRule.src, ZRule.tgt, next]
  · exact good_rulesAt M q a r hr
  · refine ⟨⟨Or.inl ⟨tapeOnly_nil, tapeOnly_nil⟩,
      Or.inr ⟨⟨[], tapeOnly_nil, rfl⟩, ⟨[], tapeOnly_nil, rfl⟩⟩, trivial, trivial⟩,
      fun L₀ R₀ => ?_⟩
    simp [switchRule, ZRule.src, ZRule.tgt, next]
  · simp only [List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨⟨Or.inl ⟨tapeOnly_nil, tapeOnly_nil⟩, Or.inl ⟨tapeOnly_one c, tapeOnly_nil⟩,
        trivial, trivial⟩, fun L₀ R₀ => ?_⟩
      simp [eraseRule, ZRule.src, ZRule.tgt, next]
    · refine ⟨⟨Or.inl ⟨tapeOnly_one c, tapeOnly_nil⟩, Or.inl ⟨tapeOnly_nil, tapeOnly_nil⟩,
        trivial, trivial⟩, fun L₀ R₀ => ?_⟩
      simp [eraseLeftRule, ZRule.src, ZRule.tgt, next]

/-- Every transition of `next` is an application of a rule. -/
theorem next_sound {z z' : Zip Γ σ} (h : next M z = some z') :
    ∃ r ∈ rules M, ∃ L₀ R₀, z = r.src L₀ R₀ ∧ z' = r.tgt L₀ R₀ := by
  rcases z with ⟨L, s, R⟩
  cases s with
  | tape => simp [next] at h
  | lm => simp [next] at h
  | rm => simp [next] at h
  | st q =>
    cases R with
    | nil => simp [next] at h
    | cons x R =>
      cases x with
      | tape a =>
        cases hM : M q a with
        | none =>
          simp only [next, stateStep, hM, Option.some.injEq] at h
          subst h
          exact ⟨⟨[], .st q, [.tape a], [], .hlt, [.tape a]⟩,
            mem_rules_of_at M q a (by simp [rulesAt, hM]), L, R, rfl, rfl⟩
        | some p =>
          obtain ⟨q', s⟩ := p
          cases s with
          | write b =>
            simp only [next, stateStep, hM, Option.some.injEq] at h
            subst h
            exact ⟨⟨[], .st q, [.tape a], [], .st q', [.tape b]⟩,
              mem_rules_of_at M q a (by simp [rulesAt, hM]), L, R, rfl, rfl⟩
          | move d =>
            cases d with
            | right =>
              simp only [next, stateStep, hM, Option.some.injEq] at h
              subst h
              exact ⟨⟨[], .st q, [.tape a], [.tape a], .st q', []⟩,
                mem_rules_of_at M q a (by simp [rulesAt, hM]), L, R, rfl, rfl⟩
            | left =>
              rcases L with _ | ⟨y, L⟩
              · simp [next, stateStep, hM] at h
              · cases y with
                | tape c =>
                  simp only [next, stateStep, hM, Option.some.injEq] at h
                  subst h
                  exact ⟨⟨[.tape c], .st q, [.tape a], [], .st q', [.tape c, .tape a]⟩,
                    mem_rules_of_at M q a (by simp [rulesAt, hM, mem_allOf]), L, R, rfl, rfl⟩
                | lm =>
                  simp only [next, stateStep, hM, Option.some.injEq] at h
                  subst h
                  exact ⟨⟨[.lm], .st q, [.tape a], [.lm], .st q', [.tape default, .tape a]⟩,
                    mem_rules_of_at M q a (by simp [rulesAt, hM]), L, R, rfl, rfl⟩
                | st => simp [next, stateStep, hM] at h
                | hlt => simp [next, stateStep, hM] at h
                | hlt' => simp [next, stateStep, hM] at h
                | rm => simp [next, stateStep, hM] at h
      | rm =>
        simp only [next, Option.some.injEq] at h
        subst h
        exact ⟨extendRule q, extendRule_mem M q, L, R, rfl, rfl⟩
      | st => simp [next] at h
      | hlt => simp [next] at h
      | hlt' => simp [next] at h
      | lm => simp [next] at h
  | hlt =>
    cases R with
    | nil => simp [next] at h
    | cons x R =>
      cases x with
      | tape c =>
        simp only [next, Option.some.injEq] at h
        subst h
        exact ⟨eraseRule c, eraseRule_mem M c, L, R, rfl, rfl⟩
      | rm =>
        simp only [next, Option.some.injEq] at h
        subst h
        exact ⟨switchRule, switchRule_mem M, L, R, rfl, rfl⟩
      | st => simp [next] at h
      | hlt => simp [next] at h
      | hlt' => simp [next] at h
      | lm => simp [next] at h
  | hlt' =>
    rcases L with _ | ⟨y, L⟩
    · simp [next] at h
    · cases y with
      | tape c =>
        simp only [next, Option.some.injEq] at h
        subst h
        exact ⟨eraseLeftRule c, eraseLeftRule_mem M c, L, R, rfl, rfl⟩
      | st => simp [next] at h
      | hlt => simp [next] at h
      | hlt' => simp [next] at h
      | lm => simp [next] at h
      | rm => simp [next] at h

/-- The Thue system of `M` relates the initial word of `l` to the final word iff forward
rewriting reaches the final word. -/
theorem wordEq_iff_reach (l : List Γ) :
    WordEq ((rules M).map ZRule.toPair) (initZ l : Zip Γ σ).word (finalZ : Zip Γ σ).word ↔
      ReflTransGen (NStep (next M)) (initZ l) finalZ := by
  constructor
  · intro h
    exact reach_of_wordEq (fun r hr => (good_rules M r hr).1)
      (fun r hr => (good_rules M r hr).2) config_finalZ (next_finalZ M) h rfl _
      (config_initZ l) rfl
  · exact wordEq_of_reach (fun _ _ h => next_sound M h)

end PostMarkov

/-! ### The Thue system simulates the machine -/

namespace PostMarkov

open Relation Turing StateTransition

variable {Γ σ : Type} [Inhabited Γ] [Inhabited σ] (M : TM0.Machine Γ σ)

/-- The word `z` represents the machine configuration `c`. -/
def Rep (c : TM0.Cfg Γ σ) (z : Zip Γ σ) : Prop :=
  ∃ u a v, z = ⟨u.map .tape ++ [.lm], .st c.q, .tape a :: (v.map .tape ++ [.rm])⟩ ∧
    c.Tape = ⟨a, ListBlank.mk u, ListBlank.mk v⟩

/-- The words at which the machine halts: a state letter reading `a` with `M q a`
undefined. -/
def stop : Zip Γ σ → Bool
  | ⟨_, .st q, .tape a :: _⟩ => (M q a).isNone
  | _ => false

/-- Forward rewriting, stopped where the machine halts. -/
def next' (z : Zip Γ σ) : Option (Zip Γ σ) := if stop M z then none else next M z

theorem next_of_next' {z z' : Zip Γ σ} (h : next' M z = some z') : next M z = some z' := by
  unfold next' at h
  split at h
  · cases h
  · exact h

theorem reach_of_reaches {z z' : Zip Γ σ} (h : Reaches (next' M) z z') :
    ReflTransGen (NStep (next M)) z z' := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (next_of_next' M (Option.mem_def.1 hab))

theorem respects : Respects (TM0.step M) (next' M) Rep := by
  intro c z hc
  obtain ⟨u, a, v, rfl, hT⟩ := hc
  rcases c with ⟨q, T⟩
  simp only at hT
  subst hT
  cases hM : M q a with
  | none =>
    have hs : TM0.step M ⟨q, ⟨a, ListBlank.mk u, ListBlank.mk v⟩⟩ = none := by
      simp [TM0.step, hM]
    rw [hs]
    simp [next', stop, hM]
  | some p =>
    obtain ⟨q', s⟩ := p
    cases s with
    | write b =>
      have hs : TM0.step M ⟨q, ⟨a, ListBlank.mk u, ListBlank.mk v⟩⟩ =
          some ⟨q', ⟨b, ListBlank.mk u, ListBlank.mk v⟩⟩ := by
        simp [TM0.step, hM, Tape.write]
      rw [hs]
      refine ⟨_, ⟨u, b, v, rfl, rfl⟩, TransGen.single ?_⟩
      simp [next', stop, next, stateStep, hM]
    | move d =>
      cases d with
      | right =>
        have hs : TM0.step M ⟨q, ⟨a, ListBlank.mk u, ListBlank.mk v⟩⟩ =
            some ⟨q', ⟨v.headI, ListBlank.mk (a :: u), ListBlank.mk v.tail⟩⟩ := by
          simp [TM0.step, hM, Tape.move]
        rw [hs]
        rcases v with _ | ⟨b, v⟩
        · refine ⟨_, ⟨a :: u, default, [], rfl, rfl⟩,
            TransGen.head (b := ⟨.tape a :: (u.map .tape ++ [.lm]), .st q', [.rm]⟩) ?_
              (TransGen.single ?_)⟩
          · simp [next', stop, next, stateStep, hM]
          · simp [next', stop, next]
        · refine ⟨_, ⟨a :: u, b, v, rfl, rfl⟩, TransGen.single ?_⟩
          simp [next', stop, next, stateStep, hM]
      | left =>
        have hs : TM0.step M ⟨q, ⟨a, ListBlank.mk u, ListBlank.mk v⟩⟩ =
            some ⟨q', ⟨u.headI, ListBlank.mk u.tail, ListBlank.mk (a :: v)⟩⟩ := by
          simp [TM0.step, hM, Tape.move]
        rw [hs]
        rcases u with _ | ⟨c, u⟩
        · refine ⟨_, ⟨[], default, a :: v, rfl, rfl⟩, TransGen.single ?_⟩
          simp [next', stop, next, stateStep, hM]
        · refine ⟨_, ⟨u, c, a :: v, rfl, rfl⟩, TransGen.single ?_⟩
          simp [next', stop, next, stateStep, hM]

theorem erase_run (L : List (Sym Γ σ)) :
    ∀ v : List Γ, ReflTransGen (NStep (next M)) ⟨L, .hlt, v.map .tape ++ [.rm]⟩
      ⟨L, .hlt, [.rm]⟩
  | [] => ReflTransGen.refl
  | c :: v => ReflTransGen.head (by simp [NStep, next]) (erase_run L v)

theorem eraseLeft_run (R : List (Sym Γ σ)) :
    ∀ u : List Γ, ReflTransGen (NStep (next M)) ⟨u.map .tape ++ [.lm], .hlt', R⟩
      ⟨[.lm], .hlt', R⟩
  | [] => ReflTransGen.refl
  | c :: u => ReflTransGen.head (by simp [NStep, next]) (eraseLeft_run R u)

/-- A represented halting configuration is rewritten to the final word. -/
theorem halt_run {c : TM0.Cfg Γ σ} {z : Zip Γ σ} (hc : Rep c z) (h : TM0.step M c = none) :
    ReflTransGen (NStep (next M)) z finalZ := by
  obtain ⟨u, a, v, rfl, hT⟩ := hc
  rcases c with ⟨q, T⟩
  simp only at hT
  subst hT
  have hM : M q a = none := by simpa [TM0.step] using h
  refine ReflTransGen.head (b := ⟨u.map .tape ++ [.lm], .hlt, (a :: v).map .tape ++ [.rm]⟩)
    (by simp [NStep, next, stateStep, hM]) ?_
  refine (erase_run M (u.map .tape ++ [.lm]) (a :: v)).trans
    (ReflTransGen.head (b := ⟨u.map .tape ++ [.lm], .hlt', [.rm]⟩)
    (by simp [NStep, next]) ?_)
  exact eraseLeft_run M _ u

/-- Reaching the final word forces `next'` to stop. -/
theorem eval_dom_of_reach {z : Zip Γ σ} (h : ReflTransGen (NStep (next M)) z finalZ) :
    (StateTransition.eval (next' M) z).Dom := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have hF : next' M finalZ = none := by simp [next', stop, finalZ, next]
    exact Part.dom_iff_mem.2 ⟨_, mem_eval.2 ⟨ReflTransGen.refl, hF⟩⟩
  | @head z w hzw _ ih =>
    by_cases hs : stop M z = true
    · have hz : next' M z = none := by simp [next', hs]
      exact Part.dom_iff_mem.2 ⟨_, mem_eval.2 ⟨ReflTransGen.refl, hz⟩⟩
    · have hz : next' M z = some w := by
        simp only [next', hs]
        exact hzw
      rw [reaches_eval (ReflTransGen.single (Option.mem_def.2 hz))]
      exact ih

theorem init_rep (l : List Γ) :
    ∃ z, Reaches (next' M) (initZ l) z ∧ Rep (TM0.init l : TM0.Cfg Γ σ) z := by
  rcases l with _ | ⟨a, l⟩
  · refine ⟨⟨[.lm], .st default, [.tape default, .rm]⟩, ReflTransGen.single ?_,
      ⟨[], default, [], rfl, ?_⟩⟩
    · simp [next', stop, next, initZ]
    · simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk']
  · refine ⟨initZ (a :: l), ReflTransGen.refl, ⟨[], a, l, rfl, ?_⟩⟩
    simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk']

/-- `M` halts on `l` iff forward rewriting reaches the final word. -/
theorem halts_iff_reach (l : List Γ) :
    (TM0.eval M l).Dom ↔ ReflTransGen (NStep (next M)) (initZ l) finalZ := by
  obtain ⟨z₁, hz₁, hrep⟩ := init_rep M l
  constructor
  · intro hdom
    have hdom' : (StateTransition.eval (TM0.step M) (TM0.init l)).Dom := hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hdom'
    obtain ⟨hreach, hhalt⟩ := mem_eval.1 hb
    obtain ⟨b₂, hb₂, hr⟩ := tr_reaches (respects M) hrep hreach
    exact (reach_of_reaches M hz₁).trans
      ((reach_of_reaches M hr).trans (halt_run M hb₂ hhalt))
  · intro h
    have h1 := eval_dom_of_reach M h
    rw [reaches_eval hz₁] at h1
    exact (tr_eval_dom (respects M) hrep).1 h1

/-- `M` halts on `l` iff the initial word of `l` is equivalent to the final word. -/
theorem halts_iff_wordEq [Fintype Γ] [Fintype σ] (l : List Γ) :
    (TM0.eval M l).Dom ↔
      WordEq ((rules M).map ZRule.toPair) (initZ l : Zip Γ σ).word (finalZ : Zip Γ σ).word :=
  (halts_iff_reach M l).trans (wordEq_iff_reach M l).symm

end PostMarkov

namespace PostMarkov

open Turing StateTransition

/-! ### Restriction of a machine to a supporting set of states -/

section Restrict

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

/-- The initial state as the default element of a supporting finite set. -/
@[instance_reducible]
def supportInhabited (S : Finset Q) (h0 : default ∈ S) : Inhabited S := ⟨⟨default, h0⟩⟩

open scoped Classical in
/-- The machine `M` with states restricted to `S`. -/
noncomputable def restrictMachine (M : TM0.Machine Γ Q) (S : Finset Q) (h0 : default ∈ S) :
    @TM0.Machine Γ S (supportInhabited S h0) := fun q a =>
  (M q.1 a).map fun p => (if h : p.1 ∈ S then ⟨p.1, h⟩ else ⟨default, h0⟩, p.2)

theorem restrict_eval_dom (M : TM0.Machine Γ Q) (S : Finset Q)
    (hS : TM0.Supports M (↑S : Set Q)) (l : List Γ) :
    (@TM0.eval Γ S (supportInhabited S hS.1) _ (restrictMachine M S hS.1) l).Dom ↔
      (TM0.eval M l).Dom := by
  let : Inhabited S := supportInhabited S hS.1
  let M' : TM0.Machine Γ S := restrictMachine M S hS.1
  let tr : TM0.Cfg Γ Q → TM0.Cfg Γ S → Prop := fun c c' => c'.q.1 = c.q ∧ c'.Tape = c.Tape
  have H : Respects (TM0.step M) (TM0.step M') tr := by
    rintro ⟨q, T⟩ ⟨q', T'⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    cases hM : M q'.1 T'.head with
    | none =>
      have hs : TM0.step M ⟨q'.1, T'⟩ = none := by simp [TM0.step, hM]
      rw [hs]
      simp [M', TM0.step, restrictMachine, hM]
    | some p =>
      obtain ⟨q₂, s⟩ := p
      have hq₂ : q₂ ∈ S := hS.2 (Option.mem_def.2 hM) q'.2
      cases s with
      | move d =>
        have hs : TM0.step M ⟨q'.1, T'⟩ = some ⟨q₂, T'.move d⟩ := by simp [TM0.step, hM]
        rw [hs]
        exact ⟨⟨⟨q₂, hq₂⟩, T'.move d⟩, ⟨rfl, rfl⟩,
          Relation.TransGen.single (by simp [M', TM0.step, restrictMachine, hM, hq₂])⟩
      | write b =>
        have hs : TM0.step M ⟨q'.1, T'⟩ = some ⟨q₂, T'.write b⟩ := by simp [TM0.step, hM]
        rw [hs]
        exact ⟨⟨⟨q₂, hq₂⟩, T'.write b⟩, ⟨rfl, rfl⟩,
          Relation.TransGen.single (by simp [M', TM0.step, restrictMachine, hM, hq₂])⟩
  exact tr_eval_dom H (a₁ := TM0.init l) (a₂ := TM0.init l) ⟨rfl, rfl⟩

end Restrict

/-! ### Numbering the letters -/

section Code

variable {Γ σ : Type}

/-- An injection of the letters into `Γ ⊕ σ ⊕ Fin 4`. -/
def Sym.toSum : Sym Γ σ → Γ ⊕ σ ⊕ Fin 4
  | .tape a => .inl a
  | .st q => .inr (.inl q)
  | .hlt => .inr (.inr 0)
  | .hlt' => .inr (.inr 1)
  | .lm => .inr (.inr 2)
  | .rm => .inr (.inr 3)

theorem Sym.toSum_injective : Function.Injective (Sym.toSum (Γ := Γ) (σ := σ)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [Sym.toSum]

instance [Finite Γ] [Finite σ] : Finite (Sym Γ σ) := Finite.of_injective _ Sym.toSum_injective

/-- A fixed numbering of the letters by `Fin (card)`. -/
noncomputable def symFin [Finite Γ] [Finite σ] (x : Sym Γ σ) : Fin (Nat.card (Sym Γ σ)) :=
  Finite.equivFin (Sym Γ σ) x

theorem symFin_injective [Finite Γ] [Finite σ] :
    Function.Injective (symFin (Γ := Γ) (σ := σ)) :=
  (Finite.equivFin (Sym Γ σ)).injective

end Code

/-- A machine with finitely many letters and states halts on `l` iff the numbered initial word
of `l` is equivalent to the numbered final word in the presentation by the numbered rules. -/
theorem halts_iff_wordEq_fin {Γ σ : Type} [Inhabited Γ] [Inhabited σ] [Fintype Γ] [Fintype σ]
    (M : TM0.Machine Γ σ) (l : List Γ) :
    (TM0.eval M l).Dom ↔
      WordEq (mapRules symFin ((rules M).map ZRule.toPair))
        ((initZ l : Zip Γ σ).word.map symFin) ((finalZ : Zip Γ σ).word.map symFin) :=
  (halts_iff_wordEq M l).trans (wordEq_map_iff symFin_injective).symm

theorem stdTapeAlphabet_finite : Finite StdTapeAlphabet := by
  let : Fintype StdStack := ⟨{.main, .rev, .aux, .stack}, by intro x; cases x <;> simp⟩
  exact inferInstanceAs (Finite (Bool × (StdStack → Option StdSymbol)))

end PostMarkov

open PostMarkov Turing

/-- **Theorem 2.5** (Markov, Post). There is a finite presentation `⟨Σ | P⟩`, with the alphabet
`Σ = Fin k`, whose word problem is undecidable: the set of pairs `(u, v) ∈ Σ* × Σ*` with
`u ≈_P v` is not computable. -/
theorem markov_post : ∃ (k : ℕ) (P : List (List (Fin k) × List (Fin k))),
    ¬ ComputablePred fun y : List (Fin k) × List (Fin k) => WordEq P y.1 y.2 := by
  let g : ℕ →. ℕ := fun m => (Denumerable.ofNat Nat.Partrec.Code m).eval 0
  have hg : Partrec g :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨Q, iq, M, S, hS, hM⟩ := partrec_concrete_tm0 g hg
  let : Inhabited Q := iq
  have : Finite StdTapeAlphabet := stdTapeAlphabet_finite
  let : Fintype StdTapeAlphabet := Fintype.ofFinite _
  let : Inhabited S := supportInhabited S hS.1
  let M' : TM0.Machine StdTapeAlphabet S := restrictMachine M S hS.1
  let k := Nat.card (Sym StdTapeAlphabet S)
  let e : Sym StdTapeAlphabet S → Fin k := symFin
  let P := mapRules e ((rules M').map ZRule.toPair)
  let f : ℕ → List (Fin k) × List (Fin k) := fun n =>
    ((initZ (standardTapeInput n) : Zip _ S).word.map e, (finalZ : Zip _ S).word.map e)
  have hf : Primrec f := by
    let hb : Bool → Fin k := fun b => e (.tape (standardTapeSymbol false (bitSymbol b)))
    have hfeq : ∀ n, ((initZ (standardTapeInput n) : Zip _ S).word.map e) =
        e .lm :: e (.st default) :: e (.tape (standardTapeSymbol true .cons)) ::
          (n.bits.reverse.map hb ++ [e .rm]) := by
      intro n
      simp [initZ, Zip.word, standard_tape_word, hb]
    have h1 : Primrec fun n : ℕ =>
        e .lm :: e (.st default) :: e (.tape (standardTapeSymbol true .cons)) ::
          (n.bits.reverse.map hb ++ [e .rm]) :=
      Primrec.list_cons.comp (Primrec.const _) <| Primrec.list_cons.comp (Primrec.const _) <|
        Primrec.list_cons.comp (Primrec.const _) <|
          Primrec.list_append.comp
            (Primrec.list_map (Primrec.list_reverse.comp nat_bits_primrec)
              ((Primrec.dom_bool hb).comp₂ Primrec₂.right))
            (Primrec.const _)
    exact Primrec.pair (h1.of_eq fun n => (hfeq n).symm) (Primrec.const _)
  refine ⟨k, P, ?_⟩
  rintro ⟨D, hD⟩
  apply ComputablePred.halting_problem 0
  refine ComputablePred.of_eq (p := fun c : Nat.Partrec.Code =>
      WordEq P (f (Encodable.encode c)).1 (f (Encodable.encode c)).2)
    ⟨fun c => D _, hD.comp (hf.to_comp.comp Computable.encode)⟩ fun c => ?_
  rw [← halts_iff_wordEq_fin M' (standardTapeInput (Encodable.encode c)),
    restrict_eval_dom M S hS, hM]
  simp [g]

end KUnif
