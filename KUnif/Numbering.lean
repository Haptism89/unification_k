module

public import KUnif.Computability

/-!
# The Gödel numbering is computable, and its range is decidable

The main theorem (`MainTheorem` in `KUnif/Statement.lean`) speaks about the set of Gödel numbers
of the unifiable formulas in the variable `p`. This file shows that the numbering `gnum` is a
reasonable one, so that the theorem does not hold for reasons that have to do with the numbering.

* `computablePred_range_gnum_onlyP`, `computablePred_range_gnum`: it is decidable whether a
  number is the Gödel number of a formula in `p`, and whether it is the Gödel number of a formula.
  The decision procedure reads the number as a list in Polish notation (`Numbering.Wf`), and is
  primitive recursive.
* `mainTheorem_iff_promise`: consequently, the set form `MainTheorem` and the promise form
  `MainTheoremPromise` of Theorem 3.13 are equivalent.
* `primcodableFormula`, `encode_eq_gnum`, `primrec_gnum`: formulas carry a `Primcodable` structure
  whose encoding is exactly `gnum`, and under it the constructors of formulas (`primrec_var`,
  `primrec_and`, `primrec_or`, `primrec_imp`, `primrec_box`) and `gnum` are primitive recursive.
-/

@[expose] public section

namespace KUnif

open Formula

namespace Numbering

/-- `Adm strict φ`: if `strict`, then `φ` contains no variable other than `p = p₀`. -/
def Adm (strict : Bool) (φ : Formula) : Prop := strict = true → OnlyP φ

theorem adm_and {s : Bool} {φ ψ : Formula} : Adm s (and φ ψ) ↔ Adm s φ ∧ Adm s ψ := by
  simp only [Adm, OnlyP, Formula.vars, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun hs n hn => h hs n (Or.inl hn), fun hs n hn => h hs n (Or.inr hn)⟩
  · rintro ⟨h1, h2⟩ hs n (hn | hn)
    · exact h1 hs n hn
    · exact h2 hs n hn

theorem adm_or {s : Bool} {φ ψ : Formula} : Adm s (or φ ψ) ↔ Adm s φ ∧ Adm s ψ := by
  simp only [Adm, OnlyP, Formula.vars, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun hs n hn => h hs n (Or.inl hn), fun hs n hn => h hs n (Or.inr hn)⟩
  · rintro ⟨h1, h2⟩ hs n (hn | hn)
    · exact h1 hs n hn
    · exact h2 hs n hn

theorem adm_imp {s : Bool} {φ ψ : Formula} : Adm s (imp φ ψ) ↔ Adm s φ ∧ Adm s ψ := by
  simp only [Adm, OnlyP, Formula.vars, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun hs n hn => h hs n (Or.inl hn), fun hs n hn => h hs n (Or.inr hn)⟩
  · rintro ⟨h1, h2⟩ hs n (hn | hn)
    · exact h1 hs n hn
    · exact h2 hs n hn

theorem adm_box {s : Bool} {φ : Formula} : Adm s (box φ) ↔ Adm s φ := by
  simp only [Adm, OnlyP, Formula.vars]

theorem adm_var {s : Bool} {i : ℕ} : Adm s (var i) ↔ (s = true → i = 0) := by
  simp only [Adm, OnlyP, Formula.vars, Set.mem_singleton_iff, forall_eq]

theorem adm_top {s : Bool} : Adm s top := fun _ n hn => by simp [Formula.vars] at hn
theorem adm_bot {s : Bool} : Adm s bot := fun _ n hn => by simp [Formula.vars] at hn

/-- One step of a parser for Polish codes. State `(n, b)`: `n` formulas remain to be read,
and if `b` the next token is the index of a variable. -/
def stepG (strict : Bool) (t : ℕ) (q : ℕ × Bool) : Option (ℕ × Bool) :=
  bif q.2 then (bif (decide (t = 0) || !strict) then some (q.1, false) else none)
  else bif decide (q.1 = 0) then none
  else bif (decide (t = 0) || decide (t = 6)) then some (q.1 - 1, false)
  else bif decide (t = 1) then some (q.1 - 1, true)
  else bif (decide (t = 2) || decide (t = 3) || decide (t = 4)) then some (q.1 + 1, false)
  else bif decide (t = 5) then some (q.1, false)
  else none

def stepF (strict : Bool) (s : Option (ℕ × Bool)) (t : ℕ) : Option (ℕ × Bool) :=
  s.bind (stepG strict t)

/-- `l` is the code of an admissible formula. -/
def Wf (strict : Bool) (l : List ℕ) : Prop :=
  l.foldl (stepF strict) (some (1, false)) = some (0, false)

theorem foldl_none (strict : Bool) : ∀ l : List ℕ, l.foldl (stepF strict) none = none
  | [] => rfl
  | _ :: l => foldl_none strict l

/-- Reading the code of an admissible formula consumes one pending formula. -/
theorem read_code (strict : Bool) : ∀ φ : Formula, Adm strict φ → ∀ (n : ℕ) (rest : List ℕ),
    (KUnif.code φ ++ rest).foldl (stepF strict) (some (n + 1, false)) =
      rest.foldl (stepF strict) (some (n, false))
  | .var i, h, n, rest => by
      have hi := adm_var.1 h
      have hc : (decide (i = 0) || !strict) = true := by
        cases strict <;> simp_all
      simp [KUnif.code, stepF, stepG, hc]
  | .top, _, n, rest => by simp [KUnif.code, stepF, stepG]
  | .bot, _, n, rest => by simp [KUnif.code, stepF, stepG]
  | .and φ ψ, h, n, rest => by
      have h' := adm_and.1 h
      have e1 := read_code strict φ h'.1 (n + 1) (KUnif.code ψ ++ rest)
      have e2 := read_code strict ψ h'.2 n rest
      simp only [KUnif.code, List.cons_append, List.foldl_cons, List.append_assoc]
      have hs : stepF strict (some (n + 1, false)) 2 = some (n + 1 + 1, false) := by
        simp [stepF, stepG]
      rw [hs, e1, e2]
  | .or φ ψ, h, n, rest => by
      have h' := adm_or.1 h
      have e1 := read_code strict φ h'.1 (n + 1) (KUnif.code ψ ++ rest)
      have e2 := read_code strict ψ h'.2 n rest
      simp only [KUnif.code, List.cons_append, List.foldl_cons, List.append_assoc]
      have hs : stepF strict (some (n + 1, false)) 3 = some (n + 1 + 1, false) := by
        simp [stepF, stepG]
      rw [hs, e1, e2]
  | .imp φ ψ, h, n, rest => by
      have h' := adm_imp.1 h
      have e1 := read_code strict φ h'.1 (n + 1) (KUnif.code ψ ++ rest)
      have e2 := read_code strict ψ h'.2 n rest
      simp only [KUnif.code, List.cons_append, List.foldl_cons, List.append_assoc]
      have hs : stepF strict (some (n + 1, false)) 4 = some (n + 1 + 1, false) := by
        simp [stepF, stepG]
      rw [hs, e1, e2]
  | .box φ, h, n, rest => by
      have e1 := read_code strict φ (adm_box.1 h) n rest
      simp only [KUnif.code, List.cons_append, List.foldl_cons]
      have hs : stepF strict (some (n + 1, false)) 5 = some (n + 1, false) := by
        simp [stepF, stepG]
      rw [hs, e1]

/-- A word accepted from state `(n, b)` is (an index followed by, if `b`) a concatenation of the
codes of `n` admissible formulas. -/
theorem parse (strict : Bool) : ∀ (l : List ℕ) (n : ℕ) (b : Bool),
    l.foldl (stepF strict) (some (n, b)) = some (0, false) →
    ∃ (pre : List ℕ) (φs : List Formula), φs.length = n ∧ (∀ φ ∈ φs, Adm strict φ) ∧
      l = pre ++ (φs.map KUnif.code).flatten ∧ (b = false → pre = []) ∧
      (b = true → ∃ i, pre = [i] ∧ (strict = true → i = 0))
  | [], n, b, h => by
      simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], [], rfl, by simp, rfl, fun _ => rfl, by simp⟩
  | t :: l, n, b, h => by
      rw [List.foldl_cons] at h
      cases b with
      | true =>
          by_cases hc : (decide (t = 0) || !strict) = true
          · have hs : stepF strict (some (n, true)) t = some (n, false) := by
              simp only [stepF, Option.bind_some, stepG, Bool.cond_true, hc]
            rw [hs] at h
            obtain ⟨pre, φs, hlen, hadm, hl, hpre, -⟩ := parse strict l n false h
            have hpre' := hpre rfl
            subst hpre'
            refine ⟨[t], φs, hlen, hadm, by simp [hl], by simp, fun _ => ⟨t, rfl, ?_⟩⟩
            intro hs'
            subst hs'
            simpa using hc
          · have hs : stepF strict (some (n, true)) t = none := by
              simp only [Bool.not_eq_true] at hc
              simp only [stepF, Option.bind_some, stepG, Bool.cond_true, hc, Bool.cond_false]
            rw [hs, foldl_none] at h
            cases h
      | false =>
          rcases n with _ | m
          · have hs : stepF strict (some (0, false)) t = none := by
              simp [stepF, stepG]
            rw [hs, foldl_none] at h
            cases h
          · -- the token `t` from state `(m + 1, false)`
            by_cases h06 : t = 0 ∨ t = 6
            · have hs : stepF strict (some (m + 1, false)) t = some (m, false) := by
                rcases h06 with rfl | rfl <;> simp [stepF, stepG]
              rw [hs] at h
              obtain ⟨pre, φs, hlen, hadm, hl, hpre, -⟩ := parse strict l m false h
              have hpre' := hpre rfl
              subst hpre'
              rcases h06 with rfl | rfl
              · exact ⟨[], bot :: φs, by simp [hlen], by
                  simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨adm_bot, hadm⟩,
                  by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
              · exact ⟨[], top :: φs, by simp [hlen], by
                  simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨adm_top, hadm⟩,
                  by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
            · by_cases h1 : t = 1
              · subst h1
                have hs : stepF strict (some (m + 1, false)) 1 = some (m, true) := by
                  simp [stepF, stepG]
                rw [hs] at h
                obtain ⟨pre, φs, hlen, hadm, hl, -, hpre⟩ := parse strict l m true h
                obtain ⟨i, rfl, hi⟩ := hpre rfl
                exact ⟨[], var i :: φs, by simp [hlen], by
                  simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨adm_var.2 hi, hadm⟩,
                  by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
              · by_cases h234 : t = 2 ∨ t = 3 ∨ t = 4
                · have hs : stepF strict (some (m + 1, false)) t = some (m + 2, false) := by
                    rcases h234 with rfl | rfl | rfl <;> simp [stepF, stepG]
                  rw [hs] at h
                  obtain ⟨pre, φs, hlen, hadm, hl, hpre, -⟩ := parse strict l (m + 2) false h
                  have hpre' := hpre rfl
                  subst hpre'
                  rcases φs with _ | ⟨φ₁, _ | ⟨φ₂, rest⟩⟩
                  · simp at hlen
                  · simp at hlen
                  · have ha1 : Adm strict φ₁ := hadm φ₁ (by simp)
                    have ha2 : Adm strict φ₂ := hadm φ₂ (by simp)
                    have har : ∀ φ ∈ rest, Adm strict φ := fun φ hφ => hadm φ (by simp [hφ])
                    simp only [List.length_cons] at hlen
                    rcases h234 with rfl | rfl | rfl
                    · exact ⟨[], and φ₁ φ₂ :: rest, by simp; omega, by
                        simp only [List.mem_cons, forall_eq_or_imp]
                        exact ⟨adm_and.2 ⟨ha1, ha2⟩, har⟩,
                        by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
                    · exact ⟨[], or φ₁ φ₂ :: rest, by simp; omega, by
                        simp only [List.mem_cons, forall_eq_or_imp]
                        exact ⟨adm_or.2 ⟨ha1, ha2⟩, har⟩,
                        by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
                    · exact ⟨[], imp φ₁ φ₂ :: rest, by simp; omega, by
                        simp only [List.mem_cons, forall_eq_or_imp]
                        exact ⟨adm_imp.2 ⟨ha1, ha2⟩, har⟩,
                        by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
                · by_cases h5 : t = 5
                  · subst h5
                    have hs : stepF strict (some (m + 1, false)) 5 = some (m + 1, false) := by
                      simp [stepF, stepG]
                    rw [hs] at h
                    obtain ⟨pre, φs, hlen, hadm, hl, hpre, -⟩ := parse strict l (m + 1) false h
                    have hpre' := hpre rfl
                    subst hpre'
                    rcases φs with _ | ⟨φ₁, rest⟩
                    · simp at hlen
                    · have ha1 : Adm strict φ₁ := hadm φ₁ (by simp)
                      have har : ∀ φ ∈ rest, Adm strict φ := fun φ hφ => hadm φ (by simp [hφ])
                      simp only [List.length_cons] at hlen
                      exact ⟨[], box φ₁ :: rest, by simp; omega, by
                        simp only [List.mem_cons, forall_eq_or_imp]
                        exact ⟨adm_box.2 ha1, har⟩,
                        by simp [hl, KUnif.code], fun _ => rfl, by simp⟩
                  · have hs : stepF strict (some (m + 1, false)) t = none := by
                      simp only [not_or] at h06 h234
                      simp [stepF, stepG, h06.1, h06.2, h1, h234.1, h234.2.1, h234.2.2, h5]
                    rw [hs, foldl_none] at h
                    cases h

theorem wf_iff (strict : Bool) (l : List ℕ) : Wf strict l ↔ ∃ φ, KUnif.code φ = l ∧ Adm strict φ := by
  constructor
  · intro h
    obtain ⟨pre, φs, hlen, hadm, hl, hpre, -⟩ := parse strict l 1 false h
    have hpre' := hpre rfl
    subst hpre'
    rcases φs with _ | ⟨φ, _ | ⟨ψ, rest⟩⟩
    · simp at hlen
    · exact ⟨φ, by simp [hl], hadm φ (by simp)⟩
    · simp at hlen
  · rintro ⟨φ, rfl, hφ⟩
    have := read_code strict φ hφ 0 []
    simpa [Wf] using this

/-! ### Primitive recursiveness -/

theorem primrec_stepG (strict : Bool) :
    Primrec₂ fun (a : Option (ℕ × Bool) × ℕ) (q : ℕ × Bool) => stepG strict a.2 q := by
  have ht : Primrec fun x : (Option (ℕ × Bool) × ℕ) × (ℕ × Bool) => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hq1 : Primrec fun x : (Option (ℕ × Bool) × ℕ) × (ℕ × Bool) => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hq2 : Primrec fun x : (Option (ℕ × Bool) × ℕ) × (ℕ × Bool) => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have deq : ∀ {f : (Option (ℕ × Bool) × ℕ) × (ℕ × Bool) → ℕ}, Primrec f → ∀ c : ℕ,
      Primrec fun x => decide (f x = c) := fun hf c =>
    PrimrecPred.decide (Primrec.eq.comp hf (Primrec.const c))
  have hsome : ∀ {f : (Option (ℕ × Bool) × ℕ) × (ℕ × Bool) → ℕ}, Primrec f → ∀ b : Bool,
      Primrec fun x => (some (f x, b) : Option (ℕ × Bool)) := fun hf b =>
    Primrec.option_some.comp (Primrec.pair hf (Primrec.const b))
  have hpred := Primrec.nat_sub.comp hq1 (Primrec.const 1)
  have hsucc := Primrec.nat_add.comp hq1 (Primrec.const 1)
  exact Primrec.cond hq2
    (Primrec.cond (Primrec.or.comp (deq ht 0) (Primrec.const (!strict)))
      (hsome hq1 false) (Primrec.const none))
    (Primrec.cond (deq hq1 0) (Primrec.const none)
      (Primrec.cond (Primrec.or.comp (deq ht 0) (deq ht 6)) (hsome hpred false)
        (Primrec.cond (deq ht 1) (hsome hpred true)
          (Primrec.cond (Primrec.or.comp (Primrec.or.comp (deq ht 2) (deq ht 3)) (deq ht 4))
            (hsome hsucc false)
            (Primrec.cond (deq ht 5) (hsome hq1 false) (Primrec.const none))))))

theorem primrec_stepF (strict : Bool) :
    Primrec fun a : Option (ℕ × Bool) × ℕ => stepF strict a.1 a.2 :=
  Primrec.option_bind Primrec.fst (primrec_stepG strict)

theorem primrecPred_wf (strict : Bool) : PrimrecPred (Wf strict) := by
  have hfold : Primrec fun l : List ℕ => l.foldl (stepF strict) (some (1, false)) :=
    (Primrec.list_foldl Primrec.id (Primrec.const (some (1, false)))
      ((primrec_stepF strict).comp Primrec.snd).to₂).of_eq fun l => rfl
  exact Primrec.eq.comp hfold (Primrec.const (some (0, false)))


instance (s : Bool) : DecidablePred (Wf s) := fun l => by unfold Wf; infer_instance

/-! The parser on two small examples: it accepts the code of `□p → (⊤ ∧ p)` and rejects the code
of `□p₁ → (⊤ ∧ p)` when only `p` is allowed. -/
example : Wf true (KUnif.code (imp (box (var 0)) (and top (var 0)))) := by decide
example : ¬ Wf true (KUnif.code (imp (box (var 1)) (and top (var 0)))) := by decide
example : Wf false (KUnif.code (imp (box (var 1)) (and top (var 0)))) := by decide

end Numbering

open Numbering

/-- The range of `gnum` on admissible formulas is a primitive recursive set of numbers. -/
theorem primrecPred_range_gnum (strict : Bool) :
    PrimrecPred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ Adm strict φ := by
  refine ((primrecPred_wf strict).comp (Primrec.ofNat (List ℕ))).of_eq fun n => ?_
  rw [wf_iff]
  constructor
  · rintro ⟨φ, hφ, ha⟩
    refine ⟨φ, ?_, ha⟩
    rw [gnum, hφ]
    exact Denumerable.encode_ofNat n
  · rintro ⟨φ, rfl, ha⟩
    refine ⟨φ, ?_, ha⟩
    exact (Denumerable.ofNat_encode (KUnif.code φ)).symm

theorem computablePred_of_primrecPred {α : Type} [Primcodable α] {p : α → Prop}
    (h : PrimrecPred p) : ComputablePred p := by
  obtain ⟨inst, h⟩ := h
  exact ⟨inst, h.to_comp⟩

/-- The set of Gödel numbers of formulas in `p₀` is decidable. -/
theorem computablePred_range_gnum_onlyP :
    ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n ∧ OnlyP φ :=
  computablePred_of_primrecPred <| (primrecPred_range_gnum true).of_eq fun n => by
    simp [Adm]

/-- The set of Gödel numbers of formulas is decidable. -/
theorem computablePred_range_gnum :
    ComputablePred fun n : ℕ => ∃ φ : Formula, gnum φ = n :=
  computablePred_of_primrecPred <| (primrecPred_range_gnum false).of_eq fun n => by
    simp [Adm]

/-- The set form and the promise form of Theorem 3.13 are equivalent. -/
theorem mainTheorem_iff_promise : MainTheorem ↔ MainTheoremPromise := by
  unfold MainTheorem MainTheoremPromise
  constructor
  · intro hset ⟨f, hf, hcorr⟩
    apply hset
    obtain ⟨inst, hr⟩ := computablePred_range_gnum_onlyP
    refine ComputablePred.computable_iff.2 ⟨fun n => decide (∃ φ : Formula, gnum φ = n ∧ OnlyP φ) && f n,
      Primrec.and.to_comp.comp hr hf, ?_⟩
    funext n
    apply propext
    constructor
    · rintro ⟨φ, rfl, hp, hu⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨φ, rfl, hp⟩, (hcorr φ hp).2 hu⟩
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨φ, rfl, hp⟩, hfφ⟩ := h
      exact ⟨φ, rfl, hp, (hcorr φ hp).1 hfφ⟩
  · intro hprom hdec
    apply hprom
    obtain ⟨inst, hc⟩ := hdec
    refine ⟨_, hc, fun φ hp => ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨ψ, hψ, -, hu⟩
      rwa [gnum_injective hψ] at hu
    · intro hu
      exact ⟨φ, rfl, hp, hu⟩



theorem wf_code (φ : Formula) : Wf false (KUnif.code φ) :=
  (wf_iff false _).2 ⟨φ, rfl, fun h => by cases h⟩

noncomputable def codeEquiv : Formula ≃ {l : List ℕ // Wf false l} where
  toFun φ := ⟨KUnif.code φ, wf_code φ⟩
  invFun l := Classical.choose ((wf_iff false l.1).1 l.2)
  left_inv φ := code_injective (Classical.choose_spec ((wf_iff false (KUnif.code φ)).1 (wf_code φ))).1
  right_inv l := Subtype.ext (Classical.choose_spec ((wf_iff false l.1).1 l.2)).1

instance primcodableWf : Primcodable {l : List ℕ // Wf false l} :=
  Primcodable.subtype (primrecPred_wf false)

noncomputable instance primcodableFormula : Primcodable Formula :=
  Primcodable.ofEquiv _ codeEquiv

/-- The encoding of this `Primcodable` structure is `gnum`. -/
theorem encode_eq_gnum (φ : Formula) : Encodable.encode φ = gnum φ := rfl

theorem primrec_code : Primrec KUnif.code :=
  (Primrec.subtype_val.comp Primrec.of_equiv).of_eq fun _ => rfl

theorem primrec_gnum : Primrec gnum := Primrec.encode.comp primrec_code

theorem symm_code (φ : Formula) : codeEquiv.symm ⟨KUnif.code φ, wf_code φ⟩ = φ :=
  codeEquiv.symm_apply_apply φ

theorem primrec_of_code {α : Type} [Primcodable α] {f : α → Formula}
    (h : Primrec fun a => KUnif.code (f a)) : Primrec f := by
  have : Primrec fun a => codeEquiv.symm ⟨KUnif.code (f a), wf_code (f a)⟩ :=
    Primrec.of_equiv_symm.comp
      (Primrec.subtype_mk (hp := primrecPred_wf false) (h := fun a => wf_code (f a)) h)
  exact this.of_eq fun a => symm_code (f a)

theorem primrec_var : Primrec Formula.var :=
  primrec_of_code (Primrec.list_cons.comp (Primrec.const 1)
    (Primrec.list_cons.comp Primrec.id (Primrec.const [])))

theorem primrec_and : Primrec₂ Formula.and :=
  primrec_of_code (Primrec.list_cons.comp (Primrec.const 2)
    (Primrec.list_append.comp (primrec_code.comp Primrec.fst) (primrec_code.comp Primrec.snd)))

theorem primrec_or : Primrec₂ Formula.or :=
  primrec_of_code (Primrec.list_cons.comp (Primrec.const 3)
    (Primrec.list_append.comp (primrec_code.comp Primrec.fst) (primrec_code.comp Primrec.snd)))

theorem primrec_imp : Primrec₂ Formula.imp :=
  primrec_of_code (Primrec.list_cons.comp (Primrec.const 4)
    (Primrec.list_append.comp (primrec_code.comp Primrec.fst) (primrec_code.comp Primrec.snd)))

theorem primrec_box : Primrec Formula.box :=
  primrec_of_code (Primrec.list_cons.comp (Primrec.const 5) primrec_code)


end KUnif
