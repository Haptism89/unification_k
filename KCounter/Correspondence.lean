module

public import KCounter.ReductionTheorem

/-! Explicit statement-level correspondence checks.
    These lemmas remove any reliance on an implicit convention about total
    substitution functions versus finite-support substitutions, and expose
    the two uniform countermodel quantifiers directly. -/
@[expose] public section

namespace KCounter.Correspondence
open Formula Machine Codes ReductionInput ReductionTheorem Countermodel
universe u

-- One more than the largest variable index, zero for ground formulas.
def variableBound : Formula → Nat
  | bot => 0
  | var n => n+1
  | neg a => variableBound a
  | conj a b => max (variableBound a) (variableBound b)
  | dia a => variableBound a

-- Identity outside a finite initial segment; hence ordinary finite support.
def finitePatch (k : Nat) (s : Nat → Formula) (n : Nat) : Formula :=
  if n < k then s n else var n

def FiniteSupport (s : Nat → Formula) : Prop :=
  ∃ k : Nat, ∀ n : Nat, k ≤ n → s n = var n

theorem finitePatch_support (k : Nat) (s : Nat → Formula) :
    FiniteSupport (finitePatch k s) := by
  refine ⟨k, ?_⟩
  intro n hn
  unfold finitePatch
  exact ite_eq_right (by omega)

-- A finite formula cannot detect the discarded part of the substitution.
theorem subst_patch (s : Nat → Formula) (f : Formula) (k : Nat) :
    variableBound f ≤ k → subst (finitePatch k s) f = subst s f := by
  induction f with
  | bot => intro _; rfl
  | var n =>
    intro h
    change n+1 ≤ k at h
    change (if n < k then s n else var n) = s n
    exact ite_eq_left (by omega)
  | neg a ih => intro h; exact congrArg neg (ih h)
  | conj a b ia ib =>
    intro h
    change max (variableBound a) (variableBound b) ≤ k at h
    change conj (subst (finitePatch k s) a) (subst (finitePatch k s) b) =
      conj (subst s a) (subst s b)
    rw [ia (Nat.le_trans (Nat.le_max_left _ _) h),
      ib (Nat.le_trans (Nat.le_max_right _ _) h)]
  | dia a ih => intro h; exact congrArg dia (ih h)

-- No change to the unification problem if substitutions must be finitely
-- supported. The original ground-unifier lemma remains useful, but a
-- substitution that maps *all* variables to ground terms need not itself
-- have finite support. Here only the relevant images are retained.
theorem unifiable_finite_support (f : Formula) :
    Unifiable.{u} f ↔ ∃ s : Nat → Formula, FiniteSupport s ∧ Valid.{u} (subst s f) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨finitePatch (variableBound f) s, finitePatch_support _ _, ?_⟩
    rw [subst_patch s f (variableBound f) (Nat.le_refl _)]
    exact hs
  · rintro ⟨s, _, hs⟩
    exact ⟨s, hs⟩

-- For the actual reduction formulas, one or two ground *formulas* suffice.
-- These are exact statements about instanceOne/Two, not proxy predicates.
theorem one_ground_image (P : Program) (a b : Config) :
    Unifiable.{u} (inputOne P a b) ↔
    ∃ p : Formula, Ground p ∧ Valid.{u} (instanceOne (typeCount P a b) P a b p) := by
  constructor
  · intro hu
    obtain ⟨s, hg, hv⟩ := (ground_unifier (inputOne P a b)).mp hu
    rw [subst_inputOne] at hv
    exact ⟨s 0, hg 0, hv⟩
  · rintro ⟨p, _, hv⟩
    refine ⟨fun _ => p, ?_⟩
    rw [subst_inputOne]
    exact hv

theorem two_ground_images (P : Program) (a b : Config) :
    Unifiable.{u} (inputTwo P a b) ↔
    ∃ p q : Formula, Ground p ∧ Ground q ∧
      Valid.{u} (instanceTwo (typeCount P a b) P a b p q) := by
  constructor
  · intro hu
    obtain ⟨s, hg, hv⟩ := (ground_unifier (inputTwo P a b)).mp hu
    rw [subst_inputTwo] at hv
    exact ⟨s 0, s 1, hg 0, hg 1, hv⟩
  · rintro ⟨p, q, _, _, hv⟩
    let s : Nat → Formula := fun n => if n = 0 then p else q
    refine ⟨s, ?_⟩
    rw [subst_inputTwo]
    exact hv

-- Direct statement of the uniformity of the negative direction: the frame
-- and root are fixed *before* all valuations and substitutions. In particular
-- the result is not just existence of a countermodel for each ground term.
theorem uniform_refuter_one (P : Program) (a b : Config) (hn : ¬ Reach P a b) :
    ∀ (v : Nat → World → Prop) (s : Nat → Formula),
      ¬ Sat (Edge (typeCount P a b) P a) v root (subst s (inputOne P a b)) := by
  intro v s
  rw [subst_inputOne]
  exact refute_instanceOne (P := P) (a := a) (v := v) b (s 0) hn

theorem uniform_refuter_two (P : Program) (a b : Config) (hn : ¬ Reach P a b) :
    ∀ (v : Nat → World → Prop) (s : Nat → Formula),
      ¬ Sat (Edge (typeCount P a b) P a) v root (subst s (inputTwo P a b)) := by
  intro v s
  rw [subst_inputTwo]
  exact refute_instanceTwo (P := P) (a := a) (v := v) b (s 0) (s 1) hn

-- No substitution at all is required for the all-valuations assertion
-- in the Markdown proof: the identity substitution is sufficient.
theorem uniform_valuation_one (P : Program) (a b : Config) (hn : ¬ Reach P a b) :
    ∀ v : Nat → World → Prop,
      ¬ Sat (Edge (typeCount P a b) P a) v root (inputOne P a b) := by
  intro v
  exact refute_instanceOne (P := P) (a := a) (v := v) b (var 0) hn

theorem uniform_valuation_two (P : Program) (a b : Config) (hn : ¬ Reach P a b) :
    ∀ v : Nat → World → Prop,
      ¬ Sat (Edge (typeCount P a b) P a) v root (inputTwo P a b) := by
  intro v
  exact refute_instanceTwo (P := P) (a := a) (v := v) b (var 0) (var 1) hn

end KCounter.Correspondence
