module

public import KCounter.Codes

/-! Concrete machine axiom, exact one-step simulation, and finite-instance
    entailment for an arbitrary finite computation. -/
@[expose] public section

namespace KCounter.Simulation

open Formula Machine Codes
universe u
variable {W : Type u}

def lhs (M : Nat) (i : Instr) (p : Formula) : Formula :=
  match i.act with
  | .inc1  => obs M i.src (L1 M p) (L2 M p)
  | .dec1  => obs M i.src (L1plus M p) (L2 M p)
  | .zero1 => obs M i.src (n1 M 0) (L2 M p)
  | .inc2  => obs M i.src (L1 M p) (L2 M p)
  | .dec2  => obs M i.src (L1 M p) (L2plus M p)
  | .zero2 => obs M i.src (L1 M p) (n2 M 0)

def rhs (M : Nat) (i : Instr) (p : Formula) : Formula :=
  match i.act with
  | .inc1  => obs M i.dst (L1plus M p) (L2 M p)
  | .dec1  => obs M i.dst (L1 M p) (L2 M p)
  | .zero1 => obs M i.dst (n1 M 0) (L2 M p)
  | .inc2  => obs M i.dst (L1 M p) (L2plus M p)
  | .dec2  => obs M i.dst (L1 M p) (L2 M p)
  | .zero2 => obs M i.dst (L1 M p) (n2 M 0)

def rule (M : Nat) (i : Instr) (p : Formula) : Formula := impl (lhs M i p) (rhs M i p)
def program (M : Nat) (P : Program) (p : Formula) : Formula :=
  andList (P.map (fun i => rule M i p))

theorem sat_program (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (p : Formula) : Sat R v x (program M P p) ↔
      ∀ i, i ∈ P → Sat R v x (rule M i p) := by
  unfold program
  rw [sat_andList]
  constructor
  · intro h i hi
    exact h _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro h f hf
    rcases List.mem_map.mp hf with ⟨i, hi, rfl⟩
    exact h i hi

-- The witness depends on the concrete edge, not on the frame or valuation.
def stepSelect (M : Nat) (a b : Config) : Formula :=
  select M (min a.first b.first) (min a.second b.second)

theorem ground_stepSelect (M : Nat) (a b : Config) : Ground (stepSelect M a b) :=
  ground_select M _ _

theorem stepSelect_tracks (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (a b : Config) : Sat R v x (stepSelect M a b) → Sat R v x (tracks M) :=
  select_tracks R v x M _ _

private theorem min_self_nat (n : Nat) : min n n = n := Nat.min_eq_left (Nat.le_refl n)
private theorem min_succ_right (n : Nat) : min n (n+1) = n := Nat.min_eq_left (Nat.le_succ n)
private theorem min_succ_left (n : Nat) : min (n+1) n = n := Nat.min_eq_right (Nat.le_succ n)

-- Both observations identify the correct configuration under the same
-- selected ground term. The numeral at a decremented counter is n+1 on
-- the source side and n on the target side. Zero is tested literally.
theorem fires_observations (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) {i : Instr} {a b : Config} (h : Fires i a b) :
    (Sat R v x (lhs M i (stepSelect M a b)) ↔ Sat R v x (config M a)) ∧
    (Sat R v x (rhs M i (stepSelect M a b)) ↔ Sat R v x (config M b)) := by
  cases h with
  | inc1 s t n m =>
    have he : stepSelect M ⟨s,n,m⟩ ⟨t,n+1,m⟩ = select M n m := by
      simp only [stepSelect, min_succ_right, min_self_nat]
    rw [he]
    exact ⟨obs_congr R v x M s _ _ _ _
      (fun y => select_L1 R v y M n m) (fun y => select_L2 R v y M n m),
      obs_congr R v x M t _ _ _ _
      (fun y => select_L1plus R v y M n m) (fun y => select_L2 R v y M n m)⟩
  | dec1 s t n m =>
    have he : stepSelect M ⟨s,n+1,m⟩ ⟨t,n,m⟩ = select M n m := by
      simp only [stepSelect, min_succ_left, min_self_nat]
    rw [he]
    exact ⟨obs_congr R v x M s _ _ _ _
      (fun y => select_L1plus R v y M n m) (fun y => select_L2 R v y M n m),
      obs_congr R v x M t _ _ _ _
      (fun y => select_L1 R v y M n m) (fun y => select_L2 R v y M n m)⟩
  | zero1 s t m =>
    have he : stepSelect M ⟨s,0,m⟩ ⟨t,0,m⟩ = select M 0 m := by
      simp only [stepSelect, min_self_nat]
    rw [he]
    exact ⟨obs_congr R v x M s _ _ _ _
      (fun _ => Iff.rfl) (fun y => select_L2 R v y M 0 m),
      obs_congr R v x M t _ _ _ _
      (fun _ => Iff.rfl) (fun y => select_L2 R v y M 0 m)⟩
  | inc2 s t n m =>
    have he : stepSelect M ⟨s,n,m⟩ ⟨t,n,m+1⟩ = select M n m := by
      simp only [stepSelect, min_succ_right, min_self_nat]
    rw [he]
    exact ⟨obs_congr R v x M s _ _ _ _
      (fun y => select_L1 R v y M n m) (fun y => select_L2 R v y M n m),
      obs_congr R v x M t _ _ _ _
      (fun y => select_L1 R v y M n m) (fun y => select_L2plus R v y M n m)⟩
  | dec2 s t n m =>
    have he : stepSelect M ⟨s,n,m+1⟩ ⟨t,n,m⟩ = select M n m := by
      simp only [stepSelect, min_succ_left, min_self_nat]
    rw [he]
    exact ⟨obs_congr R v x M s _ _ _ _
      (fun y => select_L1 R v y M n m) (fun y => select_L2plus R v y M n m),
      obs_congr R v x M t _ _ _ _
      (fun y => select_L1 R v y M n m) (fun y => select_L2 R v y M n m)⟩
  | zero2 s t n =>
    have he : stepSelect M ⟨s,n,0⟩ ⟨t,n,0⟩ = select M n 0 := by
      simp only [stepSelect, min_self_nat]
    rw [he]
    exact ⟨obs_congr R v x M s _ _ _ _
      (fun y => select_L1 R v y M n 0) (fun _ => Iff.rfl),
      obs_congr R v x M t _ _ _ _
      (fun y => select_L1 R v y M n 0) (fun _ => Iff.rfl)⟩

theorem fires_rule (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) {i : Instr} {a b : Config} (h : Fires i a b) :
    Sat R v x (rule M i (stepSelect M a b)) ↔
      (Sat R v x (config M a) → Sat R v x (config M b)) := by
  obtain ⟨ha, hb⟩ := fires_observations R v x M h
  unfold rule
  rw [sat_impl]
  exact ⟨fun h hc => hb.mp (h (ha.mpr hc)), fun h hl => hb.mpr (h (ha.mp hl))⟩

theorem one_step (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) {P : Program} {a b : Config} (h : Step P a b)
    (hA : Sat R v x (program M P (stepSelect M a b)))
    (ha : Sat R v x (config M a)) : Sat R v x (config M b) := by
  obtain ⟨i, hi, he⟩ := h
  exact (fires_rule R v x M he).mp ((sat_program R v x M P _).mp hA i hi) ha

-- The list is computable from a witness trace. Neither the input formula nor
-- its constructor will use this list or the existence of a successful run.
def instances (M : Nat) : Config → List Config → List Formula
  | _, [] => []
  | a, b :: tail => stepSelect M a b :: instances M b tail

theorem instances_ground (M : Nat) (tail : List Config) : ∀ a f,
    f ∈ instances M a tail → Ground f := by
  induction tail with
  | nil => intro a f hf; simp [instances] at hf
  | cons b tail ih =>
    intro a f hf
    change f ∈ stepSelect M a b :: instances M b tail at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ground_stepSelect M a b
    · exact ih b f hf

theorem instances_tracks (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (tail : List Config) : ∀ a f, f ∈ instances M a tail →
      Sat R v x f → Sat R v x (tracks M) := by
  induction tail with
  | nil => intro a f hf; simp [instances] at hf
  | cons b tail ih =>
    intro a f hf hs
    change f ∈ stepSelect M a b :: instances M b tail at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact stepSelect_tracks R v x M a b hs
    · exact ih b f hf hs

theorem trace_entails (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) {P : Program} {a b : Config} {tail : List Config}
    (h : Trace P a tail b) :
    Sat R v x (config M a) →
    (∀ f, f ∈ instances M a tail → Sat R v x (program M P f)) →
    Sat R v x (config M b) := by
  induction h with
  | nil a => intro ha _; exact ha
  | @cons a b c tail hs ht ih =>
    intro ha hall
    have hb := one_step R v x M hs (hall _ (by simp [instances])) ha
    exact ih hb (fun f hf => hall f (List.mem_cons.mpr (Or.inr hf)))

-- A single finite family works for all frames, valuations, and roots.
-- The order of quantifiers is crucial. This is not yet a unifier.
theorem reach_finite_instances (M : Nat) {P : Program} {a b : Config} (h : Reach P a b) :
    ∃ fs : List Formula,
      (∀ f, f ∈ fs → Ground f) ∧
      (∀ (W : Type u) (R : W → W → Prop) (v : Nat → W → Prop) (x : W) f,
        f ∈ fs → Sat R v x f → Sat R v x (tracks M)) ∧
      (∀ (W : Type u) (R : W → W → Prop) (v : Nat → W → Prop) (x : W),
        Sat R v x (config M a) →
        (∀ f, f ∈ fs → Sat R v x (program M P f)) → Sat R v x (config M b)) := by
  obtain ⟨tail, ht⟩ := reach_trace h
  refine ⟨instances M a tail, instances_ground M tail a, ?_, ?_⟩
  · intro W R v x f hf hs
    exact instances_tracks R v x M tail a f hf hs
  · intro W R v x ha hf
    exact trace_entails R v x M ht ha hf

end KCounter.Simulation
