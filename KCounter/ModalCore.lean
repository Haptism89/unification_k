module

public import Mathlib.Tactic.Common

/-! Standard monomodal syntax and Kripke semantics. No frame conditions. -/
@[expose] public section

namespace KCounter

universe u

inductive Formula where
  | bot : Formula
  | var : Nat → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | dia : Formula → Formula
  deriving Repr, DecidableEq

open Formula

def top : Formula := neg bot
def disj (a b : Formula) : Formula := neg (conj (neg a) (neg b))
def impl (a b : Formula) : Formula := disj (neg a) b
def box (a : Formula) : Formula := neg (dia (neg a))

def Sat {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop)
    (x : W) : Formula → Prop
  | bot => False
  | var n => v n x
  | neg a => ¬ Sat R v x a
  | conj a b => Sat R v x a ∧ Sat R v x b
  | dia a => ∃ y, R x y ∧ Sat R v y a

def Ground : Formula → Prop
  | bot => True
  | var _ => False
  | neg a => Ground a
  | conj a b => Ground a ∧ Ground b
  | dia a => Ground a

def subst (s : Nat → Formula) : Formula → Formula
  | bot => bot
  | var n => s n
  | neg a => neg (subst s a)
  | conj a b => conj (subst s a) (subst s b)
  | dia a => dia (subst s a)

-- Derived connectives have exactly their classical Kripke meanings.
theorem sat_top {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop) (x : W) :
    Sat R v x top := by
  change ¬ False
  exact fun h => h

theorem sat_disj {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop)
    (x : W) (a b : Formula) :
    Sat R v x (disj a b) ↔ Sat R v x a ∨ Sat R v x b := by
  classical
  change (¬ (¬ Sat R v x a ∧ ¬ Sat R v x b)) ↔ Sat R v x a ∨ Sat R v x b
  constructor
  · intro h
    by_cases ha : Sat R v x a
    · exact Or.inl ha
    · by_cases hb : Sat R v x b
      · exact Or.inr hb
      · exact False.elim (h ⟨ha, hb⟩)
  · intro h hn
    exact h.elim hn.1 hn.2

theorem sat_impl {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop)
    (x : W) (a b : Formula) :
    Sat R v x (impl a b) ↔ (Sat R v x a → Sat R v x b) := by
  classical
  rw [impl, sat_disj]
  change ((¬ Sat R v x a) ∨ Sat R v x b) ↔ (Sat R v x a → Sat R v x b)
  constructor
  · intro h ha
    exact h.elim (fun hn => False.elim (hn ha)) id
  · intro h
    by_cases ha : Sat R v x a
    · exact Or.inr (h ha)
    · exact Or.inl ha

theorem sat_box {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop)
    (x : W) (a : Formula) :
    Sat R v x (box a) ↔ ∀ y, R x y → Sat R v y a := by
  classical
  change (¬ ∃ y, R x y ∧ ¬ Sat R v y a) ↔ ∀ y, R x y → Sat R v y a
  constructor
  · intro h y hr
    by_contra hn
    exact h ⟨y, hr, hn⟩
  · intro h hh
    rcases hh with ⟨y, hr, hn⟩
    exact hn (h y hr)

theorem sat_subst {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop)
    (s : Nat → Formula) (a : Formula) : ∀ x : W,
    Sat R v x (subst s a) ↔ Sat R (fun n y => Sat R v y (s n)) x a := by
  induction a with
  | bot => intro x; rfl
  | var n => intro x; rfl
  | neg a ih => intro x; exact not_congr (ih x)
  | conj a b ia ib => intro x; exact and_congr (ia x) (ib x)
  | dia a ih =>
    intro x
    constructor
    · intro hh
      rcases hh with ⟨y, hr, hy⟩
      exact ⟨y, hr, (ih y).mp hy⟩
    · intro hh
      rcases hh with ⟨y, hr, hy⟩
      exact ⟨y, hr, (ih y).mpr hy⟩

theorem subst_ground (s : Nat → Formula) (a : Formula) :
    Ground a → subst s a = a := by
  induction a with
  | bot => intro _; rfl
  | var n => intro h; exact False.elim h
  | neg a ih => intro h; exact congrArg neg (ih h)
  | conj a b ia ib =>
    intro h
    change Ground a ∧ Ground b at h
    change conj (subst s a) (subst s b) = conj a b
    rw [ia h.1, ib h.2]
  | dia a ih => intro h; exact congrArg dia (ih h)

theorem sat_ground {W : Type u} (R : W → W → Prop)
    (v w : Nat → W → Prop) (a : Formula) : Ground a → ∀ x : W,
    Sat R v x a ↔ Sat R w x a := by
  induction a with
  | bot => intro h x; rfl
  | var n => intro h x; exact False.elim h
  | neg a ih => intro h x; exact not_congr (ih h x)
  | conj a b ia ib =>
    intro h x
    change Ground a ∧ Ground b at h
    exact and_congr (ia h.1 x) (ib h.2 x)
  | dia a ih =>
    intro h x
    constructor
    · intro hh
      rcases hh with ⟨y, hr, hy⟩
      exact ⟨y, hr, (ih h y).mp hy⟩
    · intro hh
      rcases hh with ⟨y, hr, hy⟩
      exact ⟨y, hr, (ih h y).mpr hy⟩

theorem subst_comp (s t : Nat → Formula) (a : Formula) :
    subst t (subst s a) = subst (fun n => subst t (s n)) a := by
  induction a with
  | bot => rfl
  | var n => rfl
  | neg a ih => exact congrArg neg ih
  | conj a b ia ib =>
    change conj (subst t (subst s a)) (subst t (subst s b)) =
      conj (subst (fun n => subst t (s n)) a) (subst (fun n => subst t (s n)) b)
    rw [ia, ib]
  | dia a ih => exact congrArg dia ih

def eraseVars (a : Formula) : Formula := subst (fun _ => bot) a

theorem ground_erase (a : Formula) : Ground (eraseVars a) := by
  induction a with
  | bot => exact True.intro
  | var n => exact True.intro
  | neg a ih => exact ih
  | conj a b ia ib => exact ⟨ia, ib⟩
  | dia a ih => exact ih

-- Universe-polymorphic validity: at every world in every W of the chosen universe.
-- Syntactic K, its soundness and completeness are a separate future module.
def Valid (a : Formula) : Prop :=
  ∀ (W : Type u) (R : W → W → Prop) (v : Nat → W → Prop) (x : W), Sat R v x a

def Unifiable (a : Formula) : Prop :=
  ∃ s : Nat → Formula, Valid.{u} (subst s a)

theorem valid_subst (s : Nat → Formula) (a : Formula) (h : Valid.{u} a) :
    Valid.{u} (subst s a) := by
  intro W R v x
  exact (sat_subst R v s a x).mpr (h W R (fun n y => Sat R v y (s n)) x)

theorem ground_unifier (a : Formula) :
    Unifiable.{u} a ↔
      ∃ s : Nat → Formula, (∀ n, Ground (s n)) ∧ Valid.{u} (subst s a) := by
  constructor
  · intro ⟨s, hs⟩
    refine ⟨fun n => eraseVars (s n), fun n => ground_erase (s n), ?_⟩
    have hh := valid_subst (fun _ => bot) (subst s a) hs
    rw [subst_comp] at hh
    exact hh
  · intro ⟨s, _, hs⟩
    exact ⟨s, hs⟩

-- Exact-length paths, including zero and repeated vertices.
inductive Path {W : Type u} (R : W → W → Prop) : Nat → W → W → Prop where
  | nil (x : W) : Path R 0 x x
  | cons {n : Nat} {x y z : W} : R x y → Path R n y z → Path R (n + 1) x z

def Within {W : Type u} (R : W → W → Prop) (d : Nat) (x y : W) : Prop :=
  ∃ n, n ≤ d ∧ Path R n x y

theorem within_refl {W : Type u} (R : W → W → Prop) (d : Nat) (x : W) :
    Within R d x x := ⟨0, Nat.zero_le d, Path.nil x⟩

theorem within_step {W : Type u} {R : W → W → Prop} {d : Nat} {x y z : W}
    (h : R x y) (p : Within R d y z) : Within R (d + 1) x z := by
  rcases p with ⟨n, hn, hp⟩
  exact ⟨n + 1, Nat.succ_le_succ hn, Path.cons h hp⟩

-- Bounded VARIABLE-occurrence depth, not total modal depth.
-- A ground scope can have arbitrarily large modal depth.
def Bound (d : Nat) : Formula → Prop
  | bot => True
  | var _ => True
  | neg a => Bound d a
  | conj a b => Bound d a ∧ Bound d b
  | dia a => Ground a ∨ ∃ k, d = k + 1 ∧ Bound k a

theorem sat_local {W : Type u} (R : W → W → Prop) (v w : Nat → W → Prop)
    (a : Formula) : ∀ (d : Nat) (x : W), Bound d a →
    (∀ n y, Within R d x y → (v n y ↔ w n y)) →
    (Sat R v x a ↔ Sat R w x a) := by
  induction a with
  | bot => intro d x hb h; rfl
  | var n => intro d x hb h; exact h n x (within_refl R d x)
  | neg a ih => intro d x hb h; exact not_congr (ih d x hb h)
  | conj a b ia ib =>
    intro d x hb h
    change Bound d a ∧ Bound d b at hb
    exact and_congr (ia d x hb.1 h) (ib d x hb.2 h)
  | dia a ih =>
    intro d x hb h
    change Ground a ∨ ∃ k, d = k + 1 ∧ Bound k a at hb
    rcases hb with hg | ⟨k, rfl, hk⟩
    · exact sat_ground R v w (dia a) hg x
    · constructor
      · intro hh
        rcases hh with ⟨y, hr, hy⟩
        exact ⟨y, hr, (ih k y hk (fun n z hz => h n z (within_step hr hz))).mp hy⟩
      · intro hh
        rcases hh with ⟨y, hr, hy⟩
        exact ⟨y, hr, (ih k y hk (fun n z hz => h n z (within_step hr hz))).mpr hy⟩

-- This is the locality theorem with actual simultaneous substitutions.
theorem subst_local {W : Type u} (R : W → W → Prop) (v : Nat → W → Prop)
    (s t : Nat → Formula) (a : Formula) (d : Nat) (x : W)
    (hb : Bound d a)
    (h : ∀ n y, Within R d x y → (Sat R v y (s n) ↔ Sat R v y (t n))) :
    Sat R v x (subst s a) ↔ Sat R v x (subst t a) := by
  exact (sat_subst R v s a x).trans
    ((sat_local R (fun n y => Sat R v y (s n)) (fun n y => Sat R v y (t n)) a d x hb h).trans
      (sat_subst R v t a x).symm)

end KCounter
