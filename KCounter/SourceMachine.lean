module

public import KCounter.Correspondence

/-! Independent source-machine interface: one standard command consists
    of an increment or a conditional decrement, with the two destinations
    in the latter command. Halt contributes no branches. The compilation
    into the existing elementary-branch language preserves exactly steps
    and finite reachability. Standard deterministic programs are included
    by restricting the association list to one command per source state. -/
@[expose] public section

namespace KCounter.SourceMachine
open Formula Machine ReductionInput ReductionTheorem

-- The constructor fields are named `positive` and `zero` as in the download; the linter that
-- flags a variable named like the constructor `Nat.zero` is switched off for this declaration.
set_option linter.constructorNameAsVariable false in
inductive Command where
  | inc1 (dst : Nat)
  | inc2 (dst : Nat)
  | test1 (positive zero : Nat)
  | test2 (positive zero : Nat)
  | halt
  deriving Repr, DecidableEq

abbrev SourceProgram := List (Nat × Command)

def Deterministic (P : SourceProgram) : Prop :=
  ∀ s c d, (s,c) ∈ P → (s,d) ∈ P → c = d

-- The standard conditional-decrement semantics is defined independently
-- of Machine.Fires, rather than as an abbreviation of the compiled relation.
inductive CommandFires (s : Nat) : Command → Config → Config → Prop where
  | inc1 (t n m : Nat) : CommandFires s (.inc1 t) ⟨s,n,m⟩ ⟨t,n+1,m⟩
  | inc2 (t n m : Nat) : CommandFires s (.inc2 t) ⟨s,n,m⟩ ⟨t,n,m+1⟩
  | positive1 (t u n m : Nat) : CommandFires s (.test1 t u) ⟨s,n+1,m⟩ ⟨t,n,m⟩
  | zero1 (t u m : Nat) : CommandFires s (.test1 t u) ⟨s,0,m⟩ ⟨u,0,m⟩
  | positive2 (t u n m : Nat) : CommandFires s (.test2 t u) ⟨s,n,m+1⟩ ⟨t,n,m⟩
  | zero2 (t u n : Nat) : CommandFires s (.test2 t u) ⟨s,n,0⟩ ⟨u,n,0⟩

def expand (s : Nat) : Command → List Instr
  | .inc1 t => [⟨s,t,.inc1⟩]
  | .inc2 t => [⟨s,t,.inc2⟩]
  | .test1 t u => [⟨s,t,.dec1⟩,⟨s,u,.zero1⟩]
  | .test2 t u => [⟨s,t,.dec2⟩,⟨s,u,.zero2⟩]
  | .halt => []

theorem expand_correct (s : Nat) (cmd : Command) (a b : Config) :
    CommandFires s cmd a b ↔ ∃ i, i ∈ expand s cmd ∧ Fires i a b := by
  constructor
  · intro h
    cases h with
    | inc1 t n m => exact ⟨⟨s,t,.inc1⟩, by simp [expand], Fires.inc1 s t n m⟩
    | inc2 t n m => exact ⟨⟨s,t,.inc2⟩, by simp [expand], Fires.inc2 s t n m⟩
    | positive1 t u n m => exact ⟨⟨s,t,.dec1⟩, by simp [expand], Fires.dec1 s t n m⟩
    | zero1 t u m => exact ⟨⟨s,u,.zero1⟩, by simp [expand], Fires.zero1 s u m⟩
    | positive2 t u n m => exact ⟨⟨s,t,.dec2⟩, by simp [expand], Fires.dec2 s t n m⟩
    | zero2 t u n => exact ⟨⟨s,u,.zero2⟩, by simp [expand], Fires.zero2 s u n⟩
  · rintro ⟨i,hi,hf⟩
    cases cmd with
    | inc1 t =>
      have he : i = ⟨s,t,.inc1⟩ := by simpa [expand] using hi
      subst i
      cases hf
      exact CommandFires.inc1 (s := _) _ _ _
    | inc2 t =>
      have he : i = ⟨s,t,.inc2⟩ := by simpa [expand] using hi
      subst i
      cases hf
      exact CommandFires.inc2 (s := _) _ _ _
    | test1 t u =>
      have he : i = ⟨s,t,.dec1⟩ ∨ i = ⟨s,u,.zero1⟩ := by simpa [expand] using hi
      rcases he with rfl | rfl
      · cases hf
        exact CommandFires.positive1 (s := _) _ _ _ _
      · cases hf
        exact CommandFires.zero1 (s := _) _ _ _
    | test2 t u =>
      have he : i = ⟨s,t,.dec2⟩ ∨ i = ⟨s,u,.zero2⟩ := by simpa [expand] using hi
      rcases he with rfl | rfl
      · cases hf
        exact CommandFires.positive2 (s := _) _ _ _ _
      · cases hf
        exact CommandFires.zero2 (s := _) _ _ _
    | halt => simp [expand] at hi

def compile : SourceProgram → Program
  | [] => []
  | (s,c) :: tail => expand s c ++ compile tail

theorem compile_mem (P : SourceProgram) (i : Instr) :
    i ∈ compile P ↔ ∃ e, e ∈ P ∧ i ∈ expand e.1 e.2 := by
  induction P with
  | nil => simp [compile]
  | cons e P ih =>
    rcases e with ⟨s,c⟩
    change i ∈ expand s c ++ compile P ↔ _
    rw [List.mem_append, ih]
    constructor
    · rintro (hi | ⟨e,he,hi⟩)
      · exact ⟨(s,c), by simp, hi⟩
      · exact ⟨e,List.mem_cons.mpr (Or.inr he),hi⟩
    · rintro ⟨e,he,hi⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hi
      · exact Or.inr ⟨e,he,hi⟩

def SourceStep (P : SourceProgram) (a b : Config) : Prop :=
  ∃ e, e ∈ P ∧ CommandFires e.1 e.2 a b

inductive SourceReach (P : SourceProgram) : Config → Config → Prop where
  | refl (a : Config) : SourceReach P a a
  | cons {a b c : Config} : SourceStep P a b → SourceReach P b c → SourceReach P a c

theorem compile_step (P : SourceProgram) (a b : Config) :
    SourceStep P a b ↔ Step (compile P) a b := by
  constructor
  · rintro ⟨e,he,hf⟩
    obtain ⟨i,hi,hfire⟩ := (expand_correct e.1 e.2 a b).mp hf
    exact ⟨i,(compile_mem P i).mpr ⟨e,he,hi⟩,hfire⟩
  · rintro ⟨i,hi,hfire⟩
    obtain ⟨e,he,hex⟩ := (compile_mem P i).mp hi
    exact ⟨e,he,(expand_correct e.1 e.2 a b).mpr ⟨i,hex,hfire⟩⟩

theorem compile_reach (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ Reach (compile P) a b := by
  constructor
  · intro h
    induction h with
    | refl a => exact Reach.refl a
    | cons hs _ ih => exact Reach.cons ((compile_step P _ _).mp hs) ih
  · intro h
    induction h with
    | refl a => exact SourceReach.refl a
    | cons hs _ ih => exact SourceReach.cons ((compile_step P _ _).mpr hs) ih

-- Concrete end-to-end statements for the original machine syntax.
-- Deterministic instances are a subclass; these theorems hold for all
-- source association lists and therefore require no extra determinism axiom.
theorem source_reduction_one (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ Unifiable.{0} (inputOne (compile P) a b) :=
  (compile_reach P a b).trans (Countermodel.reach_iff_unifiable_one (compile P) a b)

theorem source_reduction_two (P : SourceProgram) (a b : Config) :
    SourceReach P a b ↔ Unifiable.{0} (inputTwo (compile P) a b) :=
  (compile_reach P a b).trans (RankCompression.reach_iff_unifiable_two (compile P) a b)

end KCounter.SourceMachine
