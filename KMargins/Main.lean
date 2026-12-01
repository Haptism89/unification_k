module

public import KMargins.Compiler

/-! Final semantic reduction and metatheoretic interfaces. The classical
counter-machine halting theorem and ordinary K completeness are not imported
or postulated. The novel many-one equivalence is stated without hypotheses. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

/-- Effective input map; this definition contains no run evaluation. -/
def reduction (M : Machine) : Mono := compile (input M)

def monoWitness (M : Machine) (N : Nat) (b : Bool) : Mono := translate (witness M N b)

theorem ground_monoWitness (M : Machine) (N : Nat) (b : Bool) : Ground (monoWitness M N b) :=
  ground_translate _ (ground_witness M N b)

theorem halting_mono_valid (M : Machine) (N : Nat) (hN : (M.run N).state = M.halt) :
    Valid (subst (monoWitness M N) (reduction M)) :=
  compile_valid (input M) (witness M N) (halting_ground_valid M N hN)

theorem nonhalting_mono_uniform (M : Machine) (hn : ¬ M.Halts)
    (e : Val (Encoded (RunWorld M))) :
    ¬ Sat (fun _ : Unit => encRel (runRel M)) e (reduction M) (.main .hub) :=
  compile_uniform (runRel M) (input M) .hub (nonhalting_uniform M hn) e

/-- The nonhalting direction excludes arbitrary substitutions, including
those with variables outside the two-variable input alphabet. -/
theorem nonhalting_no_substitution {V : Type} (M : Machine) (hn : ¬ M.Halts)
    (s : Bool → Formula Unit V) : ¬ Valid (subst s (reduction M)) := by
  intro hv
  let e : V → Encoded (RunWorld M) → Prop := fun _ _ => False
  exact uniform_countermodel (fun _ : Unit => encRel (runRel M)) (reduction M)
    (.main .hub) (nonhalting_mono_uniform M hn) s e (hv _ _ e _)

/-- Main theorem: the entire new reduction, for arbitrary Kripke validity.
The theorem is independent of the external undecidability theorem. -/
theorem halts_iff_K_unifiable (M : Machine) : M.Halts ↔ Unifiable (reduction M) := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨monoWitness M N,halting_mono_valid M N hN⟩
  · rintro ⟨s,hs⟩
    apply Classical.byContradiction
    intro hn
    exact nonhalting_no_substitution M hn s hs

/-- A stronger witness statement: halting gives a ground unifier. -/
theorem halts_iff_ground_unifier (M : Machine) : M.Halts ↔
    ∃ s : Bool → Mono, (∀ b, Ground (s b)) ∧ Valid (subst s (reduction M)) := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨monoWitness M N,ground_monoWitness M N,halting_mono_valid M N hN⟩
  · rintro ⟨s,_,hs⟩
    exact (halts_iff_K_unifiable M).mpr ⟨s,hs⟩

/-- Ground the images to obtain an equivalent unifiability test on the
same alphabet. This handles the conventional arbitrary-variable language. -/
theorem valid_grounding {I V V' V'' : Type} (A : Formula I V) (s : V → Formula I V')
    (hs : Valid (subst s A)) :
    Valid (subst (fun b => subst (fun _ : V' => (.bot : Formula I V'')) (s b)) A) := by
  intro W R e x
  apply (sat_subst R e _ A x).mpr
  let f : V' → W → Prop := fun _ _ => False
  have h := (sat_subst R f s A x).mp (hs W R f x)
  have he (b : V) (y : W) :
      Sat R e (subst (fun _ : V' => (.bot : Formula I V'')) (s b)) y ↔ Sat R f (s b) y :=
    sat_subst R e (fun _ : V' => (.bot : Formula I V'')) (s b) y
  -- A valuation equality follows from the pointwise equivalence.
  have hEq : (fun b y => Sat R e (subst (fun _ : V' => (.bot : Formula I V'')) (s b)) y) =
      (fun b y => Sat R f (s b) y) := by
    funext b y
    exact propext (he b y)
  rw [hEq]
  exact h

theorem unifiable_alphabet_iff {I V V' : Type} (A : Formula I V) :
    Unifiable A ↔ ∃ s : V → Formula I V', Valid (subst s A) := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨fun b => subst (fun _ : V => (.bot : Formula I V')) (s b),valid_grounding A s hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨fun b => subst (fun _ : V' => (.bot : Formula I V)) (s b),valid_grounding A s hs⟩

/-- Explicit bridge to a syntactic presentation of K. Supply standard
Kripke soundness and completeness for that presentation. -/
theorem halts_iff_provable_instance (Provable : Mono → Prop)
    (hSC : ∀ A, Provable A ↔ Valid A) (M : Machine) :
    M.Halts ↔ ∃ s : Bool → Mono, Provable (subst s (reduction M)) := by
  rw [halts_iff_K_unifiable M]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,(hSC _).mpr hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,(hSC _).mp hs⟩

/-- The passive rule A / bottom is admissible exactly when A is not unifiable. -/
def PassiveAdmissible (A : Mono) : Prop := ∀ s : Bool → Mono,
  Valid (subst s A) → Valid (.bot : Mono)

theorem bot_not_valid : ¬ Valid (.bot : Mono) := by
  intro h
  exact h Unit (fun _ _ _ => False) (fun _ _ => False) ()

theorem passive_iff_not_unifiable (A : Mono) : PassiveAdmissible A ↔ ¬ Unifiable A := by
  constructor
  · intro h hU
    obtain ⟨s,hs⟩ := hU
    exact bot_not_valid (h s hs)
  · intro h s hs
    exact False.elim (h ⟨s,hs⟩)

theorem passive_reduction (M : Machine) : PassiveAdmissible (reduction M) ↔ ¬ M.Halts := by
  rw [passive_iff_not_unifiable, ← halts_iff_K_unifiable]

/-- Boolean decider correctness. An arbitrary Lean function is NOT claimed
to be computable; the next theorem explicitly carries an algorithm class. -/
def Decides {A : Type} (f : A → Bool) (P : A → Prop) : Prop :=
  ∀ a, f a = true ↔ P a

theorem pullback_decider (f : Mono → Bool) (h : Decides f Unifiable) :
    Decides (fun M => f (reduction M)) Machine.Halts := by
  intro M
  exact (h (reduction M)).trans (halts_iff_K_unifiable M).symm

/-- Source computability theorem and closure under this effective map are
explicit parameters. In a concrete computability formalization these are
instantiated by the two-counter halting theorem and computable composition. -/
theorem undecidability_transfer
    (MachineAlgorithm : (Machine → Bool) → Prop)
    (ModalAlgorithm : (Mono → Bool) → Prop)
    (closed : ∀ f, ModalAlgorithm f → MachineAlgorithm (fun M => f (reduction M)))
    (sourceHard : ¬ ∃ f, MachineAlgorithm f ∧ Decides f Machine.Halts) :
    ¬ ∃ f, ModalAlgorithm f ∧ Decides f Unifiable := by
  rintro ⟨f,hAlg,hf⟩
  exact sourceHard ⟨fun M => f (reduction M),closed f hAlg,pullback_decider f hf⟩
end KMargins
