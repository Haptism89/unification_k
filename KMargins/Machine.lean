module

public import KMargins.Syntax

/-! Finite deterministic two-counter programs. A state is a bounded natural;
programs are finite lists. A missing instruction jumps to the designated halt.
Instructions at the halt state are ignored by the reduction. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins

inductive Action where
  | stay | inc | dec | zero
  deriving DecidableEq, Repr

namespace Action

def enabled : Action → Nat → Prop
  | .dec, n => 0 < n
  | .zero, n => n = 0
  | _, _ => True

def base : Action → Nat → Nat
  | .dec, n => n - 1
  | _, n => n

def advance : Action → Nat → Nat
  | .inc, n => n + 1
  | .dec, n => n - 1
  | _, n => n
end Action

inductive Pattern where
  | plain | shift | zero
  deriving DecidableEq, Repr

namespace Action
def before : Action → Pattern
  | .dec => .shift
  | .zero => .zero
  | _ => .plain

def after : Action → Pattern
  | .inc => .shift
  | .zero => .zero
  | _ => .plain
end Action

namespace Pattern
/-- The exact number tested by a pattern at a chosen base. -/
def number : Pattern → Nat → Nat
  | .plain, n => n
  | .shift, n => n + 1
  | .zero, _ => 0
/-- The meaning of an instruction test on a canonical numerical chain. -/
def holds (P : Nat → Prop) : Pattern → Nat → Prop
  | .plain, n => P n
  | .shift, n => ∃ k, n = k + 1 ∧ P k
  | .zero, n => n = 0
end Pattern

namespace Action

theorem pattern_before (a : Action) (n : Nat) (h : a.enabled n) :
    a.before.number (a.base n) = n := by
  cases a <;> simp_all [enabled, before, Pattern.number, base] <;> omega

theorem pattern_after (a : Action) (n : Nat) (h : a.enabled n) :
    a.after.number (a.base n) = a.advance n := by
  cases a <;> simp_all [enabled, after, Pattern.number, base, advance] <;> omega

theorem before_enabled (a : Action) (P : Nat → Prop) (n : Nat)
    (h : a.before.holds P n) : a.enabled n := by
  cases a with
  | stay => exact True.intro
  | inc => exact True.intro
  | dec =>
    obtain ⟨k, hk, _⟩ := h
    simp [enabled, hk]
  | zero => exact h

theorem before_after (a : Action) (P : Nat → Prop) (n : Nat)
    (h : a.before.holds P n) : a.after.holds P (a.advance n) := by
  cases a with
  | stay => exact h
  | inc => exact ⟨n, rfl, h⟩
  | dec =>
    obtain ⟨k, hk, hp⟩ := h
    simpa [advance, after, Pattern.holds, hk] using hp
  | zero => exact h
end Action

structure Config (S : Type) where
  state : S
  k : Nat
  l : Nat
  deriving Repr

structure Clause (S : Type) where
  dest : S
  left : Action
  right : Action
  deriving Repr

namespace Clause
variable {S : Type}
def enabled (b : Clause S) (u : Config S) : Prop :=
  b.left.enabled u.k ∧ b.right.enabled u.l

def next (b : Clause S) (u : Config S) : Config S :=
  ⟨b.dest, b.left.advance u.k, b.right.advance u.l⟩
end Clause

inductive Instr (S : Type) where
  | inc1 (j : S) | inc2 (j : S)
  | dec1 (pos zero : S) | dec2 (pos zero : S)
  | jump (j : S)
  deriving Repr

namespace Instr
variable {S : Type}

def clauses : Instr S → List (Clause S)
  | .inc1 j => [⟨j, .inc, .stay⟩]
  | .inc2 j => [⟨j, .stay, .inc⟩]
  | .dec1 j z => [⟨j, .dec, .stay⟩, ⟨z, .zero, .stay⟩]
  | .dec2 j z => [⟨j, .stay, .dec⟩, ⟨z, .stay, .zero⟩]
  | .jump j => [⟨j, .stay, .stay⟩]

def active (i : Instr S) (u : Config S) : Clause S :=
  match i with
  | .inc1 j => ⟨j, .inc, .stay⟩
  | .inc2 j => ⟨j, .stay, .inc⟩
  | .dec1 j z => if u.k = 0 then ⟨z, .zero, .stay⟩ else ⟨j, .dec, .stay⟩
  | .dec2 j z => if u.l = 0 then ⟨z, .stay, .zero⟩ else ⟨j, .stay, .dec⟩
  | .jump j => ⟨j, .stay, .stay⟩

theorem active_mem (i : Instr S) (u : Config S) : i.active u ∈ i.clauses := by
  cases i with
  | inc1 j => simp [active, clauses]
  | inc2 j => simp [active, clauses]
  | jump j => simp [active, clauses]
  | dec1 j z => by_cases h : u.k = 0 <;> simp [active, clauses, h]
  | dec2 j z => by_cases h : u.l = 0 <;> simp [active, clauses, h]

theorem active_enabled (i : Instr S) (u : Config S) : (i.active u).enabled u := by
  cases i with
  | inc1 j => simp [active, Clause.enabled, Action.enabled]
  | inc2 j => simp [active, Clause.enabled, Action.enabled]
  | jump j => simp [active, Clause.enabled, Action.enabled]
  | dec1 j z =>
    by_cases h : u.k = 0
    · simp [active, h, Clause.enabled, Action.enabled]
    · have hp : 0 < u.k := by omega
      simp [active, h, Clause.enabled, Action.enabled, hp]
  | dec2 j z =>
    by_cases h : u.l = 0
    · simp [active, h, Clause.enabled, Action.enabled]
    · have hp : 0 < u.l := by omega
      simp [active, h, Clause.enabled, Action.enabled, hp]

theorem enabled_eq_active (i : Instr S) (u : Config S) (b : Clause S)
    (hb : b ∈ i.clauses) (he : b.enabled u) : b = i.active u := by
  cases i with
  | inc1 j =>
    simpa [clauses, active] using hb
  | inc2 j =>
    simpa [clauses, active] using hb
  | jump j =>
    simpa [clauses, active] using hb
  | dec1 j z =>
    simp only [clauses, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have h : 0 < u.k := he.1
      have hn : u.k ≠ 0 := by omega
      simp [active, hn]
    · have h : u.k = 0 := he.1
      simp [active, h]
  | dec2 j z =>
    simp only [clauses, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have h : 0 < u.l := he.2
      have hn : u.l ≠ 0 := by omega
      simp [active, hn]
    · have h : u.l = 0 := he.2
      simp [active, h]
end Instr

structure Machine where
  states : Nat
  start : Fin (states + 1)
  halt : Fin (states + 1)
  code : List (Instr (Fin (states + 1)))

namespace Machine
abbrev State (M : Machine) := Fin (M.states + 1)
abbrev Cfg (M : Machine) := Config M.State

def instr (M : Machine) (j : M.State) : Instr M.State :=
  (M.code[j.val]?).getD (.jump M.halt)

def initial (M : Machine) : M.Cfg := ⟨M.start, 0, 0⟩
def step (M : Machine) (u : M.Cfg) : M.Cfg :=
  ((M.instr u.state).active u).next u

def run (M : Machine) : Nat → M.Cfg
  | 0 => M.initial
  | n + 1 => M.step (M.run n)

def Halts (M : Machine) : Prop := ∃ n, (M.run n).state = M.halt

def Reach (M : Machine) (u : M.Cfg) : Prop := ∃ n, M.run n = u

theorem reach_initial (M : Machine) : M.Reach M.initial := ⟨0, rfl⟩

theorem reach_step (M : Machine) (u : M.Cfg) (h : M.Reach u) :
    M.Reach (M.step u) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, congrArg M.step hn⟩

theorem reach_not_halt (M : Machine) (hn : ¬ M.Halts) (u : M.Cfg)
    (hr : M.Reach u) : u.state ≠ M.halt := by
  obtain ⟨n, hu⟩ := hr
  intro h
  exact hn ⟨n, (congrArg Config.state hu).trans h⟩
end Machine
end KMargins
