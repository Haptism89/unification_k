import KMargins

/-!
# Optional checks of the download, ported

The check files of the downloaded formalization (`StatementChecks.lean`, `DefinitionChecks.lean`,
`Alignment.lean`, `HostileChecks.lean`, `Audit.lean`, `Smoke.lean`), with the namespace `KUnification` renamed to
`KMargins`. This file is not part of the library `KMargins`; run it with
`lake env lean KMarginsChecks.lean` after `lake build`. The `#eval` lines of `Smoke.lean` are kept
here only.
-/

/-! ## From `StatementChecks.lean` of the download -/


/-! Explicit statement contracts for the repaired finite-color layer and
both directions of the reduction. These tests are intended for local Lean
execution, not a claim of prior kernel verification. -/
set_option autoImplicit false
namespace KMargins
open Formula

section ColorContracts
variable {W : Type} (R : Rel W) (e : Val W)
variable (m : Nat) (L : Nat → F) (col : W → Nat)

-- All six declarations must explicitly accept both hypotheses. Merely
-- declaring them with `variable` would not include them in the statement.
example (hb : ∀ x, col x < m)
    (hc : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i))
    (cmp : Nat → Nat → Bool) (G X : F) (x : W) :
    Sat R e (edgeOp m L cmp G X) x ↔ ∃ y, D R x y ∧
      cmp (col x) (col y) = true ∧ Sat R e G x ∧ Sat R e G y ∧ Sat R e X y :=
  sat_edgeOp R e m L col hb hc cmp G X x

example (hb : ∀ x, col x < m)
    (hc : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i)) (X : F) (x : W) :
    Sat R e (incForm m L X) x ↔ ∃ y, Inc (D R) col x y ∧ Sat R e X y :=
  sat_incForm R e m L col hb hc X x

example (hb : ∀ x, col x < m)
    (hc : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i)) (x : W) :
    Sat R e (upForm m L) x ↔ Up (D R) col x :=
  sat_upForm R e m L col hb hc x

example (hb : ∀ x, col x < m)
    (hc : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i)) (X : F) (x : W) :
    Sat R e (decForm m L X) x ↔ ∃ y, Dec (D R) col x y ∧ Sat R e X y :=
  sat_decForm R e m L col hb hc X x

example (hb : ∀ x, col x < m)
    (hc : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i)) (x : W) :
    Sat R e (secondForm m L) x ↔ Second (D R) col x :=
  sat_secondForm R e m L col hb hc x

example (hb : ∀ x, col x < m)
    (hc : ∀ i x, i < m → (Sat R e (L i) x ↔ col x = i)) (x : W)
    (h : ColorDiff (D R) col x) :
    Disagrees (D R) (Sat R e (upForm m L)) x ∨
      Disagrees (D R) (Sat R e (secondForm m L)) x :=
  bits_disagree R e m L col hb hc x h
end ColorContracts

-- The two formulas assigned to p,z are independent of W, R, e and x.
example (M : Machine) (N : Nat) (h : (M.run N).state = M.halt) :
    (∀ b, Ground (monoWitness M N b)) ∧
    (∀ (W : Type) (R : Unit → W → W → Prop) (e : Val W) (x : W),
      Sat R e (subst (monoWitness M N) (reduction M)) x) :=
  ⟨ground_monoWitness M N, halting_mono_valid M N h⟩

-- A fixed negative-instance world, not a world selected after seeing e.
example (M : Machine) (hn : ¬ M.Halts) :
    ∀ e : Val (Encoded (RunWorld M)),
      ¬ Sat (fun _ : Unit => encRel (runRel M)) e (reduction M) (.main .hub) :=
  nonhalting_mono_uniform M hn

-- Ordinary simultaneous substitutions into ANY fixed propositional alphabet.
example {V : Type} (M : Machine) : M.Halts ↔
    ∃ s : Bool → Formula Unit V, Valid (subst s (reduction M)) :=
  (halts_iff_K_unifiable M).trans (unifiable_alphabet_iff (V' := V) (reduction M))

-- No finiteness hypothesis on the model in the positive direction.
example (M : Machine) : M.Halts ↔
    ∃ s : Bool → Formula Unit Bool,
      ∀ (W : Type) (R : Unit → W → W → Prop) (e : Val W) (x : W),
        Sat R e (subst s (reduction M)) x :=
  halts_iff_K_unifiable M

#print axioms KMargins.sat_edgeOp
#print axioms KMargins.sat_incForm
#print axioms KMargins.sat_upForm
#print axioms KMargins.sat_decForm
#print axioms KMargins.sat_secondForm
#print axioms KMargins.bits_disagree
end KMargins

/-! ## From `DefinitionChecks.lean` of the download -/


/-! Definitional identity checks against the displayed equations in
Manuscript_v2.md. These `rfl` tests have not been executed by a Lean kernel. -/
set_option autoImplicit false
namespace KMargins
open Formula

-- Section 3.2: literal recursive source sorts, not maximum-height sorts.
example : sort 0 = .box .s .bot := rfl
example (n : Nat) : sort (n+1) = .conj (dia .s top) (.box .s (sort n)) := rfl
example : B false = sort 0 := rfl
example : B true = sort 1 := rfl
example : H = sort 2 := rfl
example (j : Nat) : AState j = sort (j+3) := rfl
example (r : Bool) : E r 0 = .conj (B r) (.box .a .bot) := rfl
example (r : Bool) (n : Nat) : E r (n+1) = T r (E r n) := rfl
example (r : Bool) (X : F) : T r X =
  .conj (B r) (.conj (dia .a top) (.box .a (.conj (B r) X))) := rfl
example (r : Bool) (X : F) : C r X =
  .conj (dia .c (B r)) (.box .c (.impl (B r) X)) := rfl
example (j : Nat) (X Y : F) : Q j X Y =
  dia .g (.conj (sort (j+3)) (.conj (C false X) (C true Y))) := rfl
example {S : Type} (idx : S → Nat) (j : S) (k l : Nat) :
  cfgTest idx (⟨j,k,l⟩ : Config S) = Q (idx j) (E false k) (E true l) := rfl

-- Section 3.3: direct specification of all seven instruction implications.
section Instructions
variable {S : Type} (idx : S → Nat) (j d t : S)
example : (Instr.inc1 d).clauses.map (clauseForm idx j) =
  [.impl (Q (idx j) p p) (Q (idx d) (T false p) p)] := rfl
example : (Instr.inc2 d).clauses.map (clauseForm idx j) =
  [.impl (Q (idx j) p p) (Q (idx d) p (T true p))] := rfl
example : (Instr.dec1 d t).clauses.map (clauseForm idx j) =
  [.impl (Q (idx j) (T false p) p) (Q (idx d) p p),
   .impl (Q (idx j) (E false 0) p) (Q (idx t) (E false 0) p)] := rfl
example : (Instr.dec2 d t).clauses.map (clauseForm idx j) =
  [.impl (Q (idx j) p (T true p)) (Q (idx d) p p),
   .impl (Q (idx j) p (E true 0)) (Q (idx t) p (E true 0))] := rfl
example : (Instr.jump d).clauses.map (clauseForm idx j) =
  [.impl (Q (idx j) p p) (Q (idx d) p p)] := rfl
end Instructions

-- Sections 3.4 and 3.5: the guard and input formula.
example : returnTest = .conj (dia .g top) (.box .g H) := rfl
example : ret = .box .g (.box .c (.conj returnTest (.box .a returnTest))) := rfl
example (X : F) : dDia X = .disj (dia .g (dia .c (dia .g X)))
  (dia .g (dia .c (dia .a (dia .g X)))) := rfl
example (X : F) : delta X =
  .disj (.conj X (dDia (.neg X))) (.conj (.neg X) (dDia X)) := rfl
example (M : Machine) : startTest M = Q M.start.val (E false 0) (E true 0) := rfl
example (M : Machine) : goalTest M = dia .g (sort (M.halt.val+3)) := rfl
example (M : Machine) : input M =
  .impl (.conj H (.conj (startTest M) (.conj (.neg (goalTest M)) ret)))
    (.disj (.neg (Ax M)) (.disj (delta (.atom false)) (delta (.atom true)))) := rfl

-- Section 5: active stages and the actual ground substitution values.
example (A : Nat → F) (i : Nat) : firstFail A i =
  .conj (bigAnd (i+1) A) (.neg (A (i+1))) := rfl
example (M : Machine) (N : Nat) : witness M N false =
  .disj (.conj H (upForm (N+1) (stage N (runTests M))))
    (bigOr N (fun i => .conj (dia .g (stage N (runTests M) i))
      (.disj (E false (selectN M i false)) (E true (selectN M i true))))) := rfl
example (M : Machine) (N : Nat) : witness M N true =
  secondForm (N+1) (stage N (runTests M)) := rfl

-- Section 6: the compiler deliberately uses maximum-height tags.
example (i : Nat) : tag i = .conj (iterDia () 6)
  (dia () (.conj (iterDia () i) (.neg (iterDia () (i+1))))) := rfl
example (r : Role) (X : F) : translate (.box r X) =
  .box () (.impl (tag (roleIndex r)) (.box () (.impl (tag 0) (translate X)))) := rfl
example (M : Machine) : reduction M = .impl (tag 0) (translate (input M)) := rfl

end KMargins

/-! ## From `Alignment.lean` of the download -/


/-! Supplementary source-level alignment lemmas. These extend the main reduction with auxiliary manuscript observations.
The recursive uniform-height sort and its peak lemma now live in Modal.lean.
Like the main package, this file has not been kernel checked. -/
set_option autoImplicit false
namespace KMargins
open Formula

namespace Formula
variable {I V W : Type}

/-- The source manuscript sort implies the weaker maximal-height formula.
The latter is now used only in the compiler. The reverse implication
is false on branching frames. -/
theorem uniformHeight_implies_exactHeight (R : I → W → W → Prop)
    (e : V → W → Prop) (i : I) (n : Nat) (x : W)
    (h : Sat R e (uniformHeight i n) x) : Sat R e (exactHeight i n) x :=
  (sat_exactHeight R e i n x).mpr (uniformHeight_peak R e i n x h)

/-- The literal box-power in Manuscript (6.1). -/
def iterBoxBot (i : I) : Nat → Formula I V
  | 0 => .bot
  | n+1 => .box i (iterBoxBot i n)

theorem sat_iterBoxBot (R : I → W → W → Prop) (e : V → W → Prop)
    (i : I) (n : Nat) (x : W) :
    Sat R e (iterBoxBot i n) x ↔ ¬ Path (R i) n x := by
  induction n generalizing x with
  | zero => simp [iterBoxBot, Sat, Path]
  | succ n ih =>
    change (∀ y, R i x y → Sat R e (iterBoxBot i n) y) ↔
      ¬ (∃ y, R i x y ∧ Path (R i) n y)
    constructor
    · intro h hpath
      obtain ⟨y,hy,hp⟩ := hpath
      exact ((ih y).mp (h y hy)) hp
    · intro h y hy
      exact (ih y).mpr (fun hp => h ⟨y,hy,hp⟩)

theorem exactHeight_iff_manuscript_beta (R : I → W → W → Prop)
    (e : V → W → Prop) (i : I) (n : Nat) (x : W) :
    Sat R e (exactHeight i n) x ↔
    Sat R e (.conj (iterDia i n) (iterBoxBot i (n+1))) x := by
  rw [sat_exactHeight, peak_iff_exact]
  change (Path (R i) n x ∧ ¬ Path (R i) (n+1) x) ↔
    (Sat R e (iterDia i n) x ∧ Sat R e (iterBoxBot i (n+1)) x)
  rw [sat_iterDia, sat_iterBoxBot]
end Formula

/-- The general exact-height property of numerical tests asserted in §3.2.
It is stronger than E_sort and is not required by the main reduction. -/
theorem E_peak {W : Type} (R : Rel W) (e : Val W) (r : Bool)
    (n : Nat) (x : W) (h : Sat R e (E r n) x) : Peak (R .a) x n := by
  induction n generalizing x with
  | zero =>
    change Sat R e (B r) x ∧ (∀ y, R .a x y → False) at h
    refine ⟨True.intro, ?_⟩
    intro k hk
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      obtain ⟨y,hy,_⟩ := hk
      exact False.elim (h.2 y hy)
  | succ n ih =>
    have ht := (sat_T R e r (E r n) x).mp h
    exact peak_of_all_successors (R .a) x n ht.2.1
      (fun y hy => ih y (ht.2.2 y hy).2)

theorem E_number_unique {W : Type} (R : Rel W) (e : Val W)
    (r : Bool) (n k : Nat) (x : W)
    (hn : Sat R e (E r n) x) (hk : Sat R e (E r k) x) : n = k :=
  peak_unique (R .a) x (E_peak R e r n x hn) (E_peak R e r k x hk)

/-- The manuscript states equality of the return-successor set with the
singleton hub. Negative.lean proves the necessary inclusion; add existence. -/
theorem run_D_self (M : Machine) : D (runRel M) RunWorld.hub RunWorld.hub := by
  have hg := (g_hub M (.conf M.initial)).mpr ⟨M.initial,rfl,M.reach_initial⟩
  have hc := (c_conf M M.initial (.num false 0)).mpr ⟨false,rfl⟩
  have hr := (g_num M false 0 .hub).mpr rfl
  exact Or.inl ⟨.conf M.initial,.num false 0,hg,hc,hr⟩

theorem run_D_iff (M : Machine) (y : RunWorld M) :
    D (runRel M) .hub y ↔ y = .hub := by
  constructor
  · exact run_D_only M y
  · intro h
    subst y
    exact run_D_self M

/-- Explicit N=0 case of Proposition 5. -/
theorem initial_halt_valid (M : Machine) (h : M.start = M.halt) :
    Valid (input M) := by
  intro W R e x hg
  have hStart : Sat R e (cfgTest Fin.val M.initial) x := hg.2.1
  have hGoal := cfg_goal R e M M.initial x h hStart
  exact False.elim (hg.2.2.1 hGoal)

/-- Literal both-endpoint restriction used in Manuscript §6.1 (on the
full carrier before passage to the main-world subtype). -/
def mainOnlyInterpret {W : Type} (R : W → W → Prop) (r : Role) (x y : W) : Prop :=
  Tag R 0 x ∧ interpret R r x y

/-- All interpreted edges already have main endpoints on the right.
Adding the left restriction is immaterial when starting at a main point. -/
theorem mainOnly_truth {W : Type} (R : W → W → Prop) (e : Val W)
    (A : F) (x : W) (hx : Tag R 0 x) :
    Sat (mainOnlyInterpret R) e A x ↔ Sat (interpret R) e A x := by
  induction A generalizing x with
  | bot => rfl
  | atom b => rfl
  | neg A ih => simp only [Sat, ih x hx]
  | conj A B ihA ihB => simp only [Sat, ihA x hx, ihB x hx]
  | disj A B ihA ihB => simp only [Sat, ihA x hx, ihB x hx]
  | impl A B ihA ihB => simp only [Sat, ihA x hx, ihB x hx]
  | box r A ih =>
    change (∀ y, mainOnlyInterpret R r x y → Sat (mainOnlyInterpret R) e A y) ↔
      (∀ y, interpret R r x y → Sat (interpret R) e A y)
    constructor
    · intro h y hy
      obtain ⟨v,hv,ht,hvy,h0⟩ := hy
      exact (ih y h0).mp (h y ⟨hx,v,hv,ht,hvy,h0⟩)
    · intro h y hy
      obtain ⟨_,v,hv,ht,hvy,h0⟩ := hy
      exact (ih y h0).mpr (h y ⟨v,hv,ht,hvy,h0⟩)

/-- The actual main-world subtype used by Manuscript §6.1. -/
def MainWorld {W : Type} (R : W → W → Prop) := {x : W // Tag R 0 x}

def mainSubRel {W : Type} (R : W → W → Prop) (r : Role)
    (x y : MainWorld R) : Prop := interpret R r x.val y.val

/-- The manuscript's restricted model and Lean's full-carrier interpreted
model agree at every main world for every source formula and valuation. -/
theorem mainSubtype_truth {W : Type} (R : W → W → Prop) (e : Val W)
    (A : F) (x : MainWorld R) :
    Sat (mainSubRel R) (fun b y => e b y.val) A x ↔
    Sat (interpret R) e A x.val := by
  induction A generalizing x with
  | bot => rfl
  | atom b => rfl
  | neg A ih => simp only [Sat,ih]
  | conj A B ihA ihB => simp only [Sat,ihA,ihB]
  | disj A B ihA ihB => simp only [Sat,ihA,ihB]
  | impl A B ihA ihB => simp only [Sat,ihA,ihB]
  | box r A ih =>
    change (∀ y : MainWorld R, mainSubRel R r x y →
      Sat (mainSubRel R) (fun b z => e b z.val) A y) ↔
      (∀ y : W, interpret R r x.val y → Sat (interpret R) e A y)
    constructor
    · intro h y hy
      obtain ⟨v,hv,ht,hvy,h0⟩ := hy
      let z : MainWorld R := ⟨y,h0⟩
      exact (ih z).mp (h z ⟨v,hv,ht,hvy,h0⟩)
    · intro h y hy
      exact (ih y).mpr (h y.val hy)

end KMargins

#print axioms KMargins.Formula.uniformHeight_implies_exactHeight
#print axioms KMargins.Formula.exactHeight_iff_manuscript_beta
#print axioms KMargins.E_number_unique
#print axioms KMargins.run_D_iff
#print axioms KMargins.initial_halt_valid

#print axioms KMargins.mainOnly_truth

#print axioms KMargins.mainSubtype_truth

/-! ## From `HostileChecks.lean` of the download -/


/-! Independent negative-direction audit. These are additional proof scripts,
not kernel-checked declarations. They do not use halting_at_point,
nonhalting_uniform, or the final reduction theorem. -/
set_option autoImplicit false
namespace KMargins
open Formula

section UniformAudit
variable {W : Type} (R : Rel W) (M : Machine) (x : W)

def UniformRefutes : Prop := ∀ e : Val W, ¬ Sat R e (input M) x

/-- The uniform-refutation condition forces the guard and all instruction
clauses under EVERY valuation. This has no halting assumption. -/
theorem uniform_refutes_guard_ax (hU : UniformRefutes R M x) (e : Val W) :
    Sat R e (guard M) x ∧ Sat R e (Ax M) x := by
  classical
  have hn := hU e
  change ¬ (Sat R e (guard M) x →
    (¬ Sat R e (Ax M) x) ∨ Sat R e (delta p) x ∨ Sat R e (delta z) x) at hn
  constructor
  · apply Classical.byContradiction
    intro hG
    exact hn (fun hg => False.elim (hG hg))
  · apply Classical.byContradiction
    intro hA
    exact hn (fun _ => Or.inl hA)

/-- The diagonal condition is actual equality of worlds, not merely
bisimilarity or equality of the ground theories. The singleton valuation
separates any distinct return world. -/
theorem uniform_refutes_diagonal (hU : UniformRefutes R M x) (y : W)
    (hy : D R x y) : y = x := by
  classical
  apply Classical.byContradiction
  intro hne
  let e : Val W := fun _ v => v = x
  have hd : Sat R e (delta p) x := by
    apply (sat_delta R e p x).mpr
    refine ⟨y,hy,?_⟩
    intro he
    exact hne (he.mp (show x = x from rfl))
  apply hU e
  change Sat R e (guard M) x →
    (¬ Sat R e (Ax M) x) ∨ Sat R e (delta p) x ∨ Sat R e (delta z) x
  intro _
  exact Or.inr (Or.inl hd)

/-- Exact semantic contract for the uniform countermodel used in the
negative direction. No restriction on the valuation or cardinality. -/
theorem uniform_refutes_iff : UniformRefutes R M x ↔
    (∀ e : Val W, Sat R e (guard M) x ∧ Sat R e (Ax M) x) ∧
      (∀ y, D R x y → y = x) := by
  constructor
  · intro hU
    exact ⟨uniform_refutes_guard_ax R M x hU,
      uniform_refutes_diagonal R M x hU⟩
  · rintro ⟨hGA,hD⟩ e hInput
    change (Sat R e (guard M) x →
      (¬ Sat R e (Ax M) x) ∨ Sat R e (delta p) x ∨ Sat R e (delta z) x) at hInput
    have noDelta (A : F) : ¬ Sat R e (delta A) x := by
      intro hd
      obtain ⟨y,hy,hn⟩ := (sat_delta R e A x).mp hd
      have he := hD y hy
      subst y
      exact hn Iff.rfl
    rcases hInput (hGA e).1 with ha | hp | hz
    · exact ha (hGA e).2
    · exact noDelta p hp
    · exact noDelta z hz
end UniformAudit

section NumericalAudit
variable {W : Type} (R : Rel W) (e : Val W)

/-- An independent selector, for a SINGLE machine step. Unlike the genuine
unifier, it need not be uniform over all steps or over all frames. -/
def auditVal (num : Bool → Nat) : Val W := fun b v =>
  if b then False else Sat R e (E false (num false)) v ∨ Sat R e (E true (num true)) v

theorem auditVal_numeric (num : Bool → Nat) (r : Bool) (v : W) :
    (Sat R (auditVal R e num) (B r) v ∧ auditVal R e num false v) ↔
      Sat R (auditVal R e num) (E r (num r)) v := by
  let f := auditVal R e num
  have hVal : f false v ↔
      Sat R f (E false (num false)) v ∨ Sat R f (E true (num true)) v := by
    change (Sat R e (E false (num false)) v ∨ Sat R e (E true (num true)) v) ↔ _
    rw [sat_ground R e f _ (ground_E false _) v,
      sat_ground R e f _ (ground_E true _) v]
  change (Sat R f (B r) v ∧ f false v) ↔ Sat R f (E r (num r)) v
  rw [hVal]
  constructor
  · rintro ⟨hb,hl | hr⟩
    · have he := B_unique R f r false v hb (E_sort R f false _ v hl)
      subst r
      exact hl
    · have he := B_unique R f r true v hb (E_sort R f true _ v hr)
      subst r
      exact hr
  · intro he
    refine ⟨E_sort R f r _ v he,?_⟩
    cases r with
    | false => exact Or.inl he
    | true => exact Or.inr he

/-- Any uniform refuter contains a witness for every concrete configuration
of the actual run. This induction needs neither stageColor nor TwoBit. -/
theorem uniform_refuter_forces_run (M : Machine) (x : W)
    (hU : UniformRefutes R M x) (n : Nat) : Sat R e (runTests M n) x := by
  induction n with
  | zero =>
    have hG := (uniform_refutes_guard_ax R M x hU e).1
    exact hG.2.1
  | succ n ih =>
    let u := M.run n
    let b := (M.instr u.state).active u
    let num := selectN M n
    let f := auditVal R e num
    have hG := (uniform_refutes_guard_ax R M x hU e).1
    have hState : u.state ≠ M.halt := by
      intro hh
      exact hG.2.2.1 (cfg_goal R e M u x hh ih)
    have hHere : Sat R f (cfgTest Fin.val u) x :=
      (sat_ground R e f _ (ground_cfgTest Fin.val u) x).mp ih
    have hb : b.enabled u := Instr.active_enabled _ _
    have he (v : W) (r : Bool) :
        (Sat R f (B r) v ∧ f false v) ↔ Sat R f (E r (num r)) v :=
      auditVal_numeric R e num r v
    have hBefore := local_Q R f x num u.state.val b.left.before b.right.before
      (fun _ v _ _ r => he v r) (fun _ _ w _ _ _ r => he w r)
    have hAfter := local_Q R f x num b.dest.val b.left.after b.right.after
      (fun _ v _ _ r => he v r) (fun _ _ w _ _ _ r => he w r)
    have hBk : b.left.before.number (num false) = u.k := Action.pattern_before _ _ hb.1
    have hBl : b.right.before.number (num true) = u.l := Action.pattern_before _ _ hb.2
    have hAk : b.left.after.number (num false) = (b.next u).k := Action.pattern_after _ _ hb.1
    have hAl : b.right.after.number (num true) = (b.next u).l := Action.pattern_after _ _ hb.2
    rw [hBk,hBl] at hBefore
    rw [hAk,hAl] at hAfter
    have hAx := (uniform_refutes_guard_ax R M x hU f).2
    have hClause := (sat_Ax R f M x).mp hAx u.state hState b (Instr.active_mem _ _)
    change Sat R f (Q u.state.val (pat false b.left.before p) (pat true b.right.before p)) x →
      Sat R f (Q b.dest.val (pat false b.left.after p) (pat true b.right.after p)) x at hClause
    have hNext : Sat R f (cfgTest Fin.val (b.next u)) x :=
      hAfter.mp (hClause (hBefore.mpr hHere))
    exact (sat_ground R f e _ (ground_cfgTest Fin.val (b.next u)) x).mp hNext

/-- Uniform countermodels can exist only on nonhalting instances. This is
strictly an independent audit of their necessity, not a proof of unifiability
from the absence of a uniform countermodel for arbitrary modal formulas. -/
theorem uniform_refuter_implies_nonhalting (M : Machine) (x : W)
    (hU : UniformRefutes R M x) : ¬ M.Halts := by
  rintro ⟨n,hn⟩
  let f : Val W := fun _ _ => False
  have hHere := uniform_refuter_forces_run R f M x hU n
  have hG := (uniform_refutes_guard_ax R M x hU f).1
  exact hG.2.2.1 (cfg_goal R f M (M.run n) x hn hHere)
end NumericalAudit

#print axioms KMargins.uniform_refutes_iff
#print axioms KMargins.uniform_refuter_forces_run
#print axioms KMargins.uniform_refuter_implies_nonhalting
end KMargins

/-! ## From `Audit.lean` of the download -/

#print axioms KMargins.Formula.sat_subst
#print axioms KMargins.twoBit_disagreement
#print axioms KMargins.sat_secondForm
#print axioms KMargins.stageColor_spec
#print axioms KMargins.selector_on_number
#print axioms KMargins.halting_at_point
#print axioms KMargins.halting_ground_valid
#print axioms KMargins.nonhalting_uniform
#print axioms KMargins.translate_truth
#print axioms KMargins.enc_exact
#print axioms KMargins.compile_uniform
#print axioms KMargins.halts_iff_K_unifiable
#print axioms KMargins.halts_iff_ground_unifier
#print axioms KMargins.nonhalting_no_substitution
#print axioms KMargins.unifiable_alphabet_iff
#print axioms KMargins.halts_iff_provable_instance
#print axioms KMargins.passive_reduction
#print axioms KMargins.undecidability_transfer

/-! ## From `Smoke.lean` of the download -/


/-! Optional local smoke checks. They use the actual reduction definition,
not a mocked or separately implemented formula generator. -/
namespace KMargins
open Formula

def immediateHalt : Machine :=
  { states := 0, start := ⟨0, by decide⟩, halt := ⟨0, by decide⟩, code := [] }

def loopMachine : Machine :=
  { states := 1, start := ⟨0, by decide⟩, halt := ⟨1, by decide⟩,
    code := [.jump ⟨0, by decide⟩] }

theorem immediate_halts : immediateHalt.Halts := ⟨0,rfl⟩

theorem loop_run (n : Nat) : loopMachine.run n = loopMachine.initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change loopMachine.step (loopMachine.run n) = loopMachine.initial
    rw [ih]
    rfl

theorem loop_nonhalting : ¬ loopMachine.Halts := by
  rintro ⟨n,hn⟩
  rw [loop_run] at hn
  have h := congrArg Fin.val hn
  change (0 : Nat) = 1 at h
  omega

example : Unifiable (reduction immediateHalt) :=
  (halts_iff_K_unifiable immediateHalt).mp immediate_halts

example : ¬ Unifiable (reduction loopMachine) := by
  intro h
  exact loop_nonhalting ((halts_iff_K_unifiable loopMachine).mpr h)

def nodeCount {I V : Type} : Formula I V → Nat
  | .bot | .atom _ => 1
  | .neg A | .box _ A => 1 + nodeCount A
  | .conj A B | .disj A B | .impl A B => 1 + nodeCount A + nodeCount B

#eval nodeCount (reduction immediateHalt)
#eval nodeCount (reduction loopMachine)
end KMargins

