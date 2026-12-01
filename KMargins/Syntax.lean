module

/-! Batch 01. Basic multimodal syntax and arbitrary-frame semantics.
This module contains no dependency on a proof calculus or on mathlib. -/

@[expose] public section

set_option autoImplicit false

namespace KMargins

universe u v w t

inductive Formula (I : Type u) (V : Type v) where
  | bot : Formula I V
  | atom : V → Formula I V
  | neg : Formula I V → Formula I V
  | conj : Formula I V → Formula I V → Formula I V
  | disj : Formula I V → Formula I V → Formula I V
  | impl : Formula I V → Formula I V → Formula I V
  | box : I → Formula I V → Formula I V

namespace Formula

variable {I : Type u} {V : Type v} {V' : Type t} {W : Type w}

def top : Formula I V := .neg .bot

def dia (i : I) (A : Formula I V) : Formula I V := .neg (.box i (.neg A))

def subst (s : V → Formula I V') : Formula I V → Formula I V'
  | .bot => .bot
  | .atom p => s p
  | .neg A => .neg (subst s A)
  | .conj A B => .conj (subst s A) (subst s B)
  | .disj A B => .disj (subst s A) (subst s B)
  | .impl A B => .impl (subst s A) (subst s B)
  | .box i A => .box i (subst s A)

def Ground : Formula I V → Prop
  | .bot => True
  | .atom _ => False
  | .neg A => Ground A
  | .conj A B => Ground A ∧ Ground B
  | .disj A B => Ground A ∧ Ground B
  | .impl A B => Ground A ∧ Ground B
  | .box _ A => Ground A

def Sat (R : I → W → W → Prop) (e : V → W → Prop) : Formula I V → W → Prop
  | .bot, _ => False
  | .atom p, x => e p x
  | .neg A, x => ¬ Sat R e A x
  | .conj A B, x => Sat R e A x ∧ Sat R e B x
  | .disj A B, x => Sat R e A x ∨ Sat R e B x
  | .impl A B, x => Sat R e A x → Sat R e B x
  | .box i A, x => ∀ y, R i x y → Sat R e A y

@[simp] theorem sat_top (R : I → W → W → Prop) (e : V → W → Prop) (x : W) :
    Sat R e top x := by
  simp [top, Sat]

@[simp] theorem sat_dia (R : I → W → W → Prop) (e : V → W → Prop)
    (i : I) (A : Formula I V) (x : W) :
    Sat R e (dia i A) x ↔ ∃ y, R i x y ∧ Sat R e A y := by
  classical
  change (¬ ∀ y, R i x y → ¬ Sat R e A y) ↔ _
  constructor
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    intro y hxy hy
    exact h ⟨y, hxy, hy⟩
  · rintro ⟨y, hxy, hy⟩ h
    exact h y hxy hy

/-- The semantics of simultaneous, alphabet-changing substitution. -/
theorem sat_subst (R : I → W → W → Prop) (e : V' → W → Prop)
    (s : V → Formula I V') (A : Formula I V) (x : W) :
    Sat R e (subst s A) x ↔ Sat R (fun p y => Sat R e (s p) y) A x := by
  induction A generalizing x with
  | bot => rfl
  | atom p => rfl
  | neg A ih => simp only [subst, Sat, ih]
  | conj A B ihA ihB => simp only [subst, Sat, ihA, ihB]
  | disj A B ihA ihB => simp only [subst, Sat, ihA, ihB]
  | impl A B ihA ihB => simp only [subst, Sat, ihA, ihB]
  | box i A ih => simp only [subst, Sat, ih]

/-- Ground formulas are syntactically unchanged by endosubstitutions. -/
theorem subst_ground (s : V → Formula I V) (A : Formula I V)
    (h : Ground A) : subst s A = A := by
  induction A with
  | bot => rfl
  | atom p => exact False.elim h
  | neg A ih => simp only [subst, ih h]
  | conj A B ihA ihB =>
    simp only [subst, ihA h.1, ihB h.2]
  | disj A B ihA ihB =>
    simp only [subst, ihA h.1, ihB h.2]
  | impl A B ihA ihB =>
    simp only [subst, ihA h.1, ihB h.2]
  | box i A ih => exact congrArg (Formula.box i) (ih h)

/-- A substitution with ground images produces a ground formula. -/
theorem ground_subst (s : V → Formula I V') (hs : ∀ p, Ground (s p))
    (A : Formula I V) : Ground (subst s A) := by
  induction A with
  | bot => exact True.intro
  | atom p => exact hs p
  | neg A ih => exact ih
  | conj A B ihA ihB => exact ⟨ihA, ihB⟩
  | disj A B ihA ihB => exact ⟨ihA, ihB⟩
  | impl A B ihA ihB => exact ⟨ihA, ihB⟩
  | box i A ih => exact ih

/-- Ground truth is independent of the propositional valuation. -/
theorem sat_ground (R : I → W → W → Prop) (e f : V → W → Prop)
    (A : Formula I V) (h : Ground A) (x : W) :
    Sat R e A x ↔ Sat R f A x := by
  revert h x
  induction A with
  | bot => intro _ _; rfl
  | atom p => intro h _; exact False.elim h
  | neg A ih =>
    intro h x
    simp only [Sat, ih h]
  | conj A B ihA ihB =>
    intro h x
    simp only [Sat, ihA h.1, ihB h.2]
  | disj A B ihA ihB =>
    intro h x
    simp only [Sat, ihA h.1, ihB h.2]
  | impl A B ihA ihB =>
    intro h x
    simp only [Sat, ihA h.1, ihB h.2]
  | box i A ih =>
    intro h x
    simp only [Sat, ih h]

/-- A point refuting a formula under every valuation refutes each substitution
instance, even if the substitution introduces new propositional variables. -/
theorem uniform_countermodel (R : I → W → W → Prop) (A : Formula I V)
    (x : W) (h : ∀ e : V → W → Prop, ¬ Sat R e A x)
    (s : V → Formula I V') (f : V' → W → Prop) :
    ¬ Sat R f (subst s A) x := by
  intro hsat
  exact h _ ((sat_subst R f s A x).mp hsat)

/-- Finite disjunction indexed by 0,...,n-1, with empty disjunction bottom. -/
def bigOr : Nat → (Nat → Formula I V) → Formula I V
  | 0, _ => .bot
  | n + 1, f => .disj (bigOr n f) (f n)

/-- Finite conjunction indexed by 0,...,n-1, with empty conjunction top. -/
def bigAnd : Nat → (Nat → Formula I V) → Formula I V
  | 0, _ => top
  | n + 1, f => .conj (bigAnd n f) (f n)

theorem sat_bigOr (R : I → W → W → Prop) (e : V → W → Prop)
    (n : Nat) (f : Nat → Formula I V) (x : W) :
    Sat R e (bigOr n f) x ↔ ∃ i, i < n ∧ Sat R e (f i) x := by
  induction n with
  | zero => simp [bigOr, Sat]
  | succ n ih =>
    change (Sat R e (bigOr n f) x ∨ Sat R e (f n) x) ↔ _
    rw [ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hn : i < n
      · exact Or.inl ⟨i, hn, h⟩
      · have he : i = n := by omega
        subst i
        exact Or.inr h

theorem sat_bigAnd (R : I → W → W → Prop) (e : V → W → Prop)
    (n : Nat) (f : Nat → Formula I V) (x : W) :
    Sat R e (bigAnd n f) x ↔ ∀ i, i < n → Sat R e (f i) x := by
  induction n with
  | zero => simp [bigAnd]
  | succ n ih =>
    change (Sat R e (bigAnd n f) x ∧ Sat R e (f n) x) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h, hn⟩ i hi
      by_cases hlt : i < n
      · exact h i hlt
      · have he : i = n := by omega
        subst i
        exact hn
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem ground_bigOr (n : Nat) (f : Nat → Formula I V)
    (h : ∀ i, i < n → Ground (f i)) : Ground (bigOr n f) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

theorem ground_bigAnd (n : Nat) (f : Nat → Formula I V)
    (h : ∀ i, i < n → Ground (f i)) : Ground (bigAnd n f) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

end Formula
end KMargins
