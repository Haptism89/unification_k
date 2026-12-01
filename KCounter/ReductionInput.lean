module

public import KCounter.Simulation

/-! The effective reduction input and its actual simultaneous substitution
    behavior. Only the finite machine and endpoint configurations occur in
    these definitions. Successful traces are not arguments to the input. -/
@[expose] public section

namespace KCounter.ReductionInput

open Formula Machine Codes Simulation GroundSelector
universe u

def programMax : Program → Nat
  | [] => 0
  | i :: P => max (max i.src i.dst) (programMax P)

def typeCount (P : Program) (a b : Config) : Nat :=
  max (max a.state b.state) (programMax P) + 4

theorem programMax_bound (P : Program) : ∀ i, i ∈ P →
    i.src ≤ programMax P ∧ i.dst ≤ programMax P := by
  induction P with
  | nil => intro i hi; simp at hi
  | cons j P ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)⟩
    · obtain ⟨hs, ht⟩ := ih i hi
      exact ⟨Nat.le_trans hs (Nat.le_max_right _ _), Nat.le_trans ht (Nat.le_max_right _ _)⟩

theorem typeCount_endpoints (P : Program) (a b : Config) :
    a.state + 3 < typeCount P a b ∧ b.state + 3 < typeCount P a b := by
  have ha := Nat.le_trans (Nat.le_max_left a.state b.state)
    (Nat.le_max_left (max a.state b.state) (programMax P))
  have hb := Nat.le_trans (Nat.le_max_right a.state b.state)
    (Nat.le_max_left (max a.state b.state) (programMax P))
  unfold typeCount
  omega

theorem typeCount_instruction (P : Program) (a b : Config) (i : Instr) (hi : i ∈ P) :
    i.src + 3 < typeCount P a b ∧ i.dst + 3 < typeCount P a b := by
  obtain ⟨hs, ht⟩ := programMax_bound P i hi
  have hm := Nat.le_max_right (max a.state b.state) (programMax P)
  unfold typeCount
  omega

def instanceOne (M : Nat) (P : Program) (a b : Config) (p : Formula) : Formula :=
  impl (andList [hub M, config M a, program M P p, agree (hub M) p 8]) (config M b)

def instanceTwo (M : Nat) (P : Program) (a b : Config) (p q : Formula) : Formula :=
  impl (andList [hub M, config M a, program M P p, agree (hub M) p 4, agree (hub M) q 4])
    (config M b)

def inputOne (P : Program) (a b : Config) : Formula :=
  instanceOne (typeCount P a b) P a b (var 0)

def inputTwo (P : Program) (a b : Config) : Formula :=
  instanceTwo (typeCount P a b) P a b (var 0) (var 1)

-- Substitution distributes over the derived syntax by definition.
theorem subst_impl (s : Nat → Formula) (a b : Formula) :
    subst s (impl a b) = impl (subst s a) (subst s b) := rfl

theorem subst_disj (s : Nat → Formula) (a b : Formula) :
    subst s (disj a b) = disj (subst s a) (subst s b) := rfl

theorem subst_andList (s : Nat → Formula) (fs : List Formula) :
    subst s (andList fs) = andList (fs.map (subst s)) := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    change conj (subst s a) (subst s (andList fs)) =
      conj (subst s a) (andList (fs.map (subst s)))
    rw [ih]

theorem subst_boxN (s : Nat → Formula) (d : Nat) (a : Formula) :
    subst s (boxN d a) = boxN d (subst s a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change box (subst s (boxN d a)) = box (boxN d (subst s a))
    rw [ih]

theorem subst_allWithin (s : Nat → Formula) (d : Nat) (a : Formula) :
    subst s (allWithin d a) = allWithin d (subst s a) := by
  have hm : ∀ ns : List Nat,
      (ns.map (fun n => boxN n a)).map (subst s) =
        ns.map (fun n => boxN n (subst s a)) := by
    intro ns
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      change subst s (boxN n a) :: (ns.map (fun k => boxN k a)).map (subst s) =
        boxN n (subst s a) :: ns.map (fun k => boxN k (subst s a))
      rw [subst_boxN, ih]
  unfold allWithin
  rw [subst_andList, hm]

theorem subst_agree (s : Nat → Formula) (U p : Formula) (d : Nat) :
    subst s (agree U p d) = agree (subst s U) (subst s p) d := by
  simp only [agree, subst_disj, subst_allWithin, subst_impl]
  rfl

theorem subst_obs (s : Nat → Formula) (M st : Nat) (a b : Formula) :
    subst s (obs M st a b) = obs M st (subst s a) (subst s b) := by
  change dia (conj (subst s (record M st)) (conj (dia (subst s a)) (dia (subst s b)))) = _
  rw [subst_ground s _ (ground_record M st)]
  rfl

theorem subst_L1 (s : Nat → Formula) (M : Nat) (p : Formula) :
    subst s (L1 M p) = L1 M (subst s p) := by
  change conj (subst s (track1 M)) (subst s p) = _
  rw [subst_ground s _ (ground_track1 M)]
  rfl

theorem subst_L2 (s : Nat → Formula) (M : Nat) (p : Formula) :
    subst s (L2 M p) = L2 M (subst s p) := by
  change conj (subst s (track2 M)) (subst s p) = _
  rw [subst_ground s _ (ground_track2 M)]
  rfl

theorem subst_L1plus (s : Nat → Formula) (M : Nat) (p : Formula) :
    subst s (L1plus M p) = L1plus M (subst s p) := by
  change conj (subst s (track1 M)) (dia (subst s (L1 M p))) = _
  rw [subst_ground s _ (ground_track1 M), subst_L1]
  rfl

theorem subst_L2plus (s : Nat → Formula) (M : Nat) (p : Formula) :
    subst s (L2plus M p) = L2plus M (subst s p) := by
  change conj (subst s (track2 M)) (dia (subst s (L2 M p))) = _
  rw [subst_ground s _ (ground_track2 M), subst_L2]
  rfl

theorem subst_n1 (s : Nat → Formula) (M n : Nat) : subst s (n1 M n) = n1 M n :=
  subst_ground s _ (ground_num _ (ground_track1 M) n)

theorem subst_n2 (s : Nat → Formula) (M n : Nat) : subst s (n2 M n) = n2 M n :=
  subst_ground s _ (ground_num _ (ground_track2 M) n)

theorem subst_lhs (s : Nat → Formula) (M : Nat) (i : Instr) (p : Formula) :
    subst s (lhs M i p) = lhs M i (subst s p) := by
  cases i with
  | mk src dst act =>
    cases act <;> simp only [lhs, subst_obs, subst_L1, subst_L2, subst_L1plus, subst_L2plus, subst_n1, subst_n2]

theorem subst_rhs (s : Nat → Formula) (M : Nat) (i : Instr) (p : Formula) :
    subst s (rhs M i p) = rhs M i (subst s p) := by
  cases i with
  | mk src dst act =>
    cases act <;> simp only [rhs, subst_obs, subst_L1, subst_L2, subst_L1plus, subst_L2plus, subst_n1, subst_n2]

theorem subst_rule (s : Nat → Formula) (M : Nat) (i : Instr) (p : Formula) :
    subst s (rule M i p) = rule M i (subst s p) := by
  unfold rule
  rw [subst_impl, subst_lhs, subst_rhs]

theorem subst_program (s : Nat → Formula) (M : Nat) (P : Program) (p : Formula) :
    subst s (program M P p) = program M P (subst s p) := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    change conj (subst s (rule M i p)) (subst s (program M P p)) =
      conj (rule M i (subst s p)) (program M P (subst s p))
    rw [subst_rule, ih]

theorem subst_hub (s : Nat → Formula) (M : Nat) : subst s (hub M) = hub M :=
  subst_ground s _ (ground_hub M)

theorem subst_config (s : Nat → Formula) (M : Nat) (c : Config) :
    subst s (config M c) = config M c := subst_ground s _ (ground_config M c)

theorem subst_inputOne (s : Nat → Formula) (P : Program) (a b : Config) :
    subst s (inputOne P a b) = instanceOne (typeCount P a b) P a b (s 0) := by
  unfold inputOne instanceOne
  rw [subst_impl, subst_andList]
  simp only [List.map_cons, List.map_nil, subst_program, subst_agree, subst_hub, subst_config]
  rfl

theorem subst_inputTwo (s : Nat → Formula) (P : Program) (a b : Config) :
    subst s (inputTwo P a b) = instanceTwo (typeCount P a b) P a b (s 0) (s 1) := by
  unfold inputTwo instanceTwo
  rw [subst_impl, subst_andList]
  simp only [List.map_cons, List.map_nil, subst_program, subst_agree, subst_hub, subst_config]
  rfl

end KCounter.ReductionInput
