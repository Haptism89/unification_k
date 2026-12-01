module

public import KCounter.RankCompression

/-! Final exact semantic reduction and its explicit interface to syntactic
    theoremhood and computability. No source-hardness or completeness axiom
    is declared. The standard external results remain named prerequisites
    of the recursion-theoretic corollary, rather than disguised proofs. -/
@[expose] public section

namespace KCounter.ReductionTheorem
open Formula Machine ReductionInput Compression Countermodel RankCompression Occurrence

structure Instance where
  machine : Program
  start : Config
  target : Config
  deriving Repr, DecidableEq

def accepts (x : Instance) : Prop := Reach x.machine x.start x.target

def reduceOne (x : Instance) : Formula := inputOne x.machine x.start x.target

def reduceTwo (x : Instance) : Formula := inputTwo x.machine x.start x.target

theorem reduction_one (x : Instance) : accepts x ↔ Unifiable.{0} (reduceOne x) :=
  reach_iff_unifiable_one x.machine x.start x.target

theorem reduction_two (x : Instance) : accepts x ↔ Unifiable.{0} (reduceTwo x) :=
  reach_iff_unifiable_two x.machine x.start x.target

theorem reduction_bound_one (x : Instance) : Bound 8 (reduceOne x) :=
  bound_inputOne x.machine x.start x.target

theorem reduction_bound_two (x : Instance) : Bound 4 (reduceTwo x) :=
  bound_inputTwo x.machine x.start x.target

-- Explicit variable support, independently of total modal depth.
def UsesOnly (allowed : Nat → Prop) : Formula → Prop
  | bot => True
  | var n => allowed n
  | neg a => UsesOnly allowed a
  | conj a b => UsesOnly allowed a ∧ UsesOnly allowed b
  | dia a => UsesOnly allowed a

theorem ground_usesOnly (allowed : Nat → Prop) (a : Formula) (ha : Ground a) :
    UsesOnly allowed a := by
  induction a with
  | bot => trivial
  | var n => exact False.elim ha
  | neg a ih => exact ih ha
  | conj a b ia ib => exact ⟨ia ha.1,ib ha.2⟩
  | dia a ih => exact ih ha

theorem subst_usesOnly (allowed : Nat → Prop) (s : Nat → Formula)
    (hs : ∀ n, UsesOnly allowed (s n)) (a : Formula) : UsesOnly allowed (subst s a) := by
  induction a with
  | bot => trivial
  | var n => exact hs n
  | neg a ih => exact ih
  | conj a b ia ib => exact ⟨ia,ib⟩
  | dia a ih => exact ih

-- Use the already-proved exact substitution identities with an erasing
-- substitution that fixes precisely the permitted variables. This checks
-- support on the actual finite input without traversing each derived def.
theorem usesOnly_of_fixed (allowed : Nat → Prop) (s : Nat → Formula)
    (hs : ∀ n, UsesOnly allowed (s n)) (a : Formula) (he : subst s a = a) :
    UsesOnly allowed a := by
  rw [← he]
  exact subst_usesOnly allowed s hs a

theorem reduction_uses_one (x : Instance) : UsesOnly (fun n => n = 0) (reduceOne x) := by
  let s : Nat → Formula := fun n => if n = 0 then var 0 else bot
  apply usesOnly_of_fixed (fun n => n = 0) s
  · intro n
    unfold s
    split
    · rfl
    · trivial
  · unfold reduceOne
    exact (subst_inputOne s x.machine x.start x.target).trans (by rfl)

theorem reduction_uses_two (x : Instance) : UsesOnly (fun n => n ≤ 1) (reduceTwo x) := by
  let s : Nat → Formula := fun n => if n ≤ 1 then var n else bot
  apply usesOnly_of_fixed (fun n => n ≤ 1) s
  · intro n
    unfold s
    split
    · assumption
    · trivial
  · unfold reduceTwo
    exact (subst_inputTwo s x.machine x.start x.target).trans (by rfl)

-- Ordinary K's soundness and completeness identify derivability with
-- Valid.{0}. The following theorem explicitly takes that bridge as a
-- hypothesis. It is not a formalization of completeness itself.
theorem reduction_to_derivability (Prov : Formula → Prop)
    (hK : ∀ f, Prov f ↔ Valid.{0} f) (x : Instance) :
    accepts x ↔ ∃ s : Nat → Formula, Prov (subst s (reduceOne x)) := by
  rw [reduction_one x]
  constructor
  · rintro ⟨s,hs⟩; exact ⟨s,(hK _).mpr hs⟩
  · rintro ⟨s,hs⟩; exact ⟨s,(hK _).mp hs⟩

-- Admissibility of the single-premise rule f / bottom, using the same
-- semantic theoremhood as above.
def AdmissibleToBottom (f : Formula) : Prop :=
  ∀ s : Nat → Formula, Valid.{0} (subst s f) → Valid.{0} (subst s bot)

theorem not_valid_bot : ¬ Valid.{0} bot := by
  intro h
  exact h Unit (fun _ _ => False) (fun _ _ => False) ()

theorem admissibleToBottom_iff (f : Formula) :
    AdmissibleToBottom f ↔ ¬ Unifiable.{0} f := by
  constructor
  · intro h hu
    obtain ⟨s,hs⟩ := hu
    exact not_valid_bot (h s hs)
  · intro h s hs
    exact False.elim (h ⟨s,hs⟩)

theorem reduction_admissibility (x : Instance) :
    AdmissibleToBottom (reduceOne x) ↔ ¬ accepts x := by
  rw [admissibleToBottom_iff, ← reduction_one x]

-- An exact Boolean decider for target inputs would pull back to one for
-- source instances by ordinary function composition. This is a correctness
-- theorem, not an assertion that Lean's classical Decidable is computability.
def Answers {α : Type} (p : α → Prop) (d : α → Bool) : Prop :=
  ∀ x, d x = true ↔ p x

theorem decider_pullback (d : Formula → Bool) (hd : Answers Unifiable.{0} d) :
    Answers accepts (fun x => d (reduceOne x)) := by
  intro x
  exact (hd (reduceOne x)).trans (reduction_one x).symm

end KCounter.ReductionTheorem
