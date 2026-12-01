module

public import KCounter.ModalCore

/-! Two-counter machines as six elementary branches. A zero-test instruction
    is compiled into a positive-decrement branch and a zero branch. No
    determinism assumption is needed for the simulation lemmas. -/
@[expose] public section

namespace KCounter.Machine

inductive Action where
  | inc1 | dec1 | zero1 | inc2 | dec2 | zero2
  deriving DecidableEq, Repr

structure Instr where
  src : Nat
  dst : Nat
  act : Action
  deriving DecidableEq, Repr

structure Config where
  state : Nat
  first : Nat
  second : Nat
  deriving DecidableEq, Repr

abbrev Program := List Instr

inductive Fires : Instr → Config → Config → Prop where
  | inc1 (s t n m : Nat) : Fires ⟨s,t,.inc1⟩ ⟨s,n,m⟩ ⟨t,n+1,m⟩
  | dec1 (s t n m : Nat) : Fires ⟨s,t,.dec1⟩ ⟨s,n+1,m⟩ ⟨t,n,m⟩
  | zero1 (s t m : Nat) : Fires ⟨s,t,.zero1⟩ ⟨s,0,m⟩ ⟨t,0,m⟩
  | inc2 (s t n m : Nat) : Fires ⟨s,t,.inc2⟩ ⟨s,n,m⟩ ⟨t,n,m+1⟩
  | dec2 (s t n m : Nat) : Fires ⟨s,t,.dec2⟩ ⟨s,n,m+1⟩ ⟨t,n,m⟩
  | zero2 (s t n : Nat) : Fires ⟨s,t,.zero2⟩ ⟨s,n,0⟩ ⟨t,n,0⟩

def Step (P : Program) (a b : Config) : Prop :=
  ∃ i, i ∈ P ∧ Fires i a b

inductive Reach (P : Program) : Config → Config → Prop where
  | refl (a : Config) : Reach P a a
  | cons {a b c : Config} : Step P a b → Reach P b c → Reach P a c

theorem reach_trans {P : Program} {a b c : Config}
    (hab : Reach P a b) : Reach P b c → Reach P a c := by
  induction hab with
  | refl _ => intro hbc; exact hbc
  | cons h _ ih => intro hbc; exact Reach.cons h (ih hbc)

theorem step_reach {P : Program} {a b : Config} (h : Step P a b) : Reach P a b :=
  Reach.cons h (Reach.refl b)

-- Reachable-set closure used later in the countermodel.
theorem reachable_closed {P : Program} {a b c : Config}
    (hab : Reach P a b) (hbc : Step P b c) : Reach P a c :=
  reach_trans hab (step_reach hbc)

-- Explicit finite witness, in Prop; no extraction of data from arbitrary
-- reachability proofs by elimination into Type is used.
inductive Trace (P : Program) : Config → List Config → Config → Prop where
  | nil (a : Config) : Trace P a [] a
  | cons {a b c : Config} {tail : List Config} :
      Step P a b → Trace P b tail c → Trace P a (b :: tail) c

theorem reach_trace {P : Program} {a b : Config} (h : Reach P a b) :
    ∃ tail, Trace P a tail b := by
  induction h with
  | refl a => exact ⟨[], Trace.nil a⟩
  | cons h _ ih =>
    obtain ⟨tail, ht⟩ := ih
    exact ⟨_, Trace.cons h ht⟩

theorem trace_reach {P : Program} {a b : Config} {tail : List Config}
    (h : Trace P a tail b) : Reach P a b := by
  induction h with
  | nil a => exact Reach.refl a
  | cons hs _ ih => exact Reach.cons hs ih

end KCounter.Machine
