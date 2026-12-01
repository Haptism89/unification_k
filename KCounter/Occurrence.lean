module

public import KCounter.ReductionInput

/-! Variable-occurrence depth, and the precise guarded locality lemma.
    Large ground tags and numerals do not consume the variable budget. -/
@[expose] public section

namespace KCounter.Occurrence

open Formula Machine Codes Simulation ReductionInput
universe u
variable {W : Type u}

theorem bound_ground (d : Nat) (a : Formula) : Ground a → Bound d a := by
  induction a with
  | bot => intro _; trivial
  | var n => intro _; trivial
  | neg a ih => intro h; exact ih h
  | conj a b ia ib => intro h; exact ⟨ia h.1, ib h.2⟩
  | dia a ih => intro h; exact Or.inl h

theorem bound_mono (a : Formula) : ∀ d e, d ≤ e → Bound d a → Bound e a := by
  induction a with
  | bot => intro d e h hb; trivial
  | var n => intro d e h hb; trivial
  | neg a ih => intro d e h hb; exact ih d e h hb
  | conj a b ia ib => intro d e h hb; exact ⟨ia d e h hb.1, ib d e h hb.2⟩
  | dia a ih =>
    intro d e h hb
    rcases hb with hg | ⟨k, rfl, hk⟩
    · exact Or.inl hg
    · cases e with
      | zero => omega
      | succ e => exact Or.inr ⟨e, rfl, ih k e (Nat.le_of_succ_le_succ h) hk⟩

theorem bound_dia (d : Nat) (a : Formula) (ha : Bound d a) : Bound (d+1) (dia a) :=
  Or.inr ⟨d, rfl, ha⟩

theorem bound_box (d : Nat) (a : Formula) (ha : Bound d a) : Bound (d+1) (box a) :=
  Or.inr ⟨d, rfl, ha⟩

theorem bound_andList (d : Nat) (fs : List Formula) :
    (∀ a, a ∈ fs → Bound d a) → Bound d (andList fs) := by
  induction fs with
  | nil => intro _; trivial
  | cons a fs ih =>
    intro h
    exact ⟨h a (by simp), ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))⟩

theorem bound_boxN (a : Formula) (d n : Nat) (ha : Bound d a) : Bound (d+n) (boxN n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact bound_box (d+n) _ ih

theorem bound_allWithin (d : Nat) (a : Formula) (ha : Bound 0 a) : Bound d (allWithin d a) := by
  apply bound_andList
  intro f hf
  rcases List.mem_map.mp hf with ⟨n, hn, rfl⟩
  apply bound_mono (boxN n a) n d (Nat.le_of_lt_succ (List.mem_range.mp hn))
  simpa only [Nat.zero_add] using bound_boxN a 0 n ha

theorem bound_agree (U : Formula) (hU : Ground U) (n d : Nat) : Bound d (agree U (var n) d) :=
  ⟨bound_allWithin d _ ⟨bound_ground 0 U hU, True.intro⟩,
    bound_allWithin d _ ⟨bound_ground 0 U hU, True.intro⟩⟩

theorem bound_obs (M st d : Nat) (a b : Formula) (ha : Bound d a) (hb : Bound d b) :
    Bound (d+2) (obs M st a b) :=
  bound_dia (d+1) _ ⟨bound_ground (d+1) _ (ground_record M st), bound_dia d a ha, bound_dia d b hb⟩

theorem bound_rule (M : Nat) (i : Instr) (n : Nat) : Bound 3 (rule M i (var n)) := by
  have h1 : Bound 1 (L1 M (var n)) := ⟨bound_ground 1 _ (ground_track1 M), True.intro⟩
  have h2 : Bound 1 (L2 M (var n)) := ⟨bound_ground 1 _ (ground_track2 M), True.intro⟩
  have hp1 : Bound 1 (L1plus M (var n)) :=
    ⟨bound_ground 1 _ (ground_track1 M), bound_dia 0 _ ⟨bound_ground 0 _ (ground_track1 M), True.intro⟩⟩
  have hp2 : Bound 1 (L2plus M (var n)) :=
    ⟨bound_ground 1 _ (ground_track2 M), bound_dia 0 _ ⟨bound_ground 0 _ (ground_track2 M), True.intro⟩⟩
  have hz1 : Bound 1 (n1 M 0) := bound_ground 1 _ (ground_num _ (ground_track1 M) 0)
  have hz2 : Bound 1 (n2 M 0) := bound_ground 1 _ (ground_num _ (ground_track2 M) 0)
  cases i with
  | mk s t act =>
    cases act with
    | inc1 => exact ⟨bound_obs M s 1 _ _ h1 h2, bound_obs M t 1 _ _ hp1 h2⟩
    | dec1 => exact ⟨bound_obs M s 1 _ _ hp1 h2, bound_obs M t 1 _ _ h1 h2⟩
    | zero1 => exact ⟨bound_obs M s 1 _ _ hz1 h2, bound_obs M t 1 _ _ hz1 h2⟩
    | inc2 => exact ⟨bound_obs M s 1 _ _ h1 h2, bound_obs M t 1 _ _ h1 hp2⟩
    | dec2 => exact ⟨bound_obs M s 1 _ _ h1 hp2, bound_obs M t 1 _ _ h1 h2⟩
    | zero2 => exact ⟨bound_obs M s 1 _ _ h1 hz2, bound_obs M t 1 _ _ h1 hz2⟩

theorem bound_program (M : Nat) (P : Program) (n : Nat) : Bound 3 (program M P (var n)) := by
  apply bound_andList
  intro f hf
  rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
  exact bound_rule M i n

theorem bound_inputOne (P : Program) (a b : Config) : Bound 8 (inputOne P a b) := by
  let M := typeCount P a b
  exact ⟨⟨bound_ground 8 _ (ground_hub M), bound_ground 8 _ (ground_config M a),
    bound_mono _ 3 8 (by decide) (bound_program M P 0), bound_agree _ (ground_hub M) 0 8, True.intro⟩,
    bound_ground 8 _ (ground_config M b)⟩

theorem bound_inputTwo (P : Program) (a b : Config) : Bound 4 (inputTwo P a b) := by
  let M := typeCount P a b
  exact ⟨⟨bound_ground 4 _ (ground_hub M), bound_ground 4 _ (ground_config M a),
    bound_mono _ 3 4 (by decide) (bound_program M P 0), bound_agree _ (ground_hub M) 0 4,
    bound_agree _ (ground_hub M) 1 4, True.intro⟩, bound_ground 4 _ (ground_config M b)⟩

-- Guarding the data variable by the disjoint union of the tracks.
def guarded (M : Nat) (p : Formula) : Formula := conj (tracks M) p

theorem guarded_L1 (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (p : Formula) :
    Sat R v x (L1 M (guarded M p)) ↔ Sat R v x (L1 M p) := by
  constructor
  · intro h; exact ⟨h.1, h.2.2⟩
  · intro h
    exact ⟨h.1, (sat_disj R v x (track1 M) (track2 M)).mpr (Or.inl h.1), h.2⟩

theorem guarded_L2 (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (p : Formula) :
    Sat R v x (L2 M (guarded M p)) ↔ Sat R v x (L2 M p) := by
  constructor
  · intro h; exact ⟨h.1, h.2.2⟩
  · intro h
    exact ⟨h.1, (sat_disj R v x (track1 M) (track2 M)).mpr (Or.inr h.1), h.2⟩

theorem guarded_L1plus (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (p : Formula) :
    Sat R v x (L1plus M (guarded M p)) ↔ Sat R v x (L1plus M p) := by
  constructor
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (guarded_L1 R v y M p).mp hy⟩
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (guarded_L1 R v y M p).mpr hy⟩

theorem guarded_L2plus (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (p : Formula) :
    Sat R v x (L2plus M (guarded M p)) ↔ Sat R v x (L2plus M p) := by
  constructor
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (guarded_L2 R v y M p).mp hy⟩
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (guarded_L2 R v y M p).mpr hy⟩

theorem guarded_lhs (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (i : Instr) (p : Formula) :
    Sat R v x (lhs M i (guarded M p)) ↔ Sat R v x (lhs M i p) := by
  cases i with
  | mk s t act =>
    cases act with
    | inc1 => exact obs_congr R v x M s _ _ _ _ (fun y => guarded_L1 R v y M p) (fun y => guarded_L2 R v y M p)
    | dec1 => exact obs_congr R v x M s _ _ _ _ (fun y => guarded_L1plus R v y M p) (fun y => guarded_L2 R v y M p)
    | zero1 => exact obs_congr R v x M s _ _ _ _ (fun _ => Iff.rfl) (fun y => guarded_L2 R v y M p)
    | inc2 => exact obs_congr R v x M s _ _ _ _ (fun y => guarded_L1 R v y M p) (fun y => guarded_L2 R v y M p)
    | dec2 => exact obs_congr R v x M s _ _ _ _ (fun y => guarded_L1 R v y M p) (fun y => guarded_L2plus R v y M p)
    | zero2 => exact obs_congr R v x M s _ _ _ _ (fun y => guarded_L1 R v y M p) (fun _ => Iff.rfl)

theorem guarded_rhs (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (i : Instr) (p : Formula) :
    Sat R v x (rhs M i (guarded M p)) ↔ Sat R v x (rhs M i p) := by
  cases i with
  | mk s t act =>
    cases act with
    | inc1 => exact obs_congr R v x M t _ _ _ _ (fun y => guarded_L1plus R v y M p) (fun y => guarded_L2 R v y M p)
    | dec1 => exact obs_congr R v x M t _ _ _ _ (fun y => guarded_L1 R v y M p) (fun y => guarded_L2 R v y M p)
    | zero1 => exact obs_congr R v x M t _ _ _ _ (fun _ => Iff.rfl) (fun y => guarded_L2 R v y M p)
    | inc2 => exact obs_congr R v x M t _ _ _ _ (fun y => guarded_L1 R v y M p) (fun y => guarded_L2plus R v y M p)
    | dec2 => exact obs_congr R v x M t _ _ _ _ (fun y => guarded_L1 R v y M p) (fun y => guarded_L2 R v y M p)
    | zero2 => exact obs_congr R v x M t _ _ _ _ (fun y => guarded_L1 R v y M p) (fun _ => Iff.rfl)

theorem guarded_rule (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (i : Instr) (p : Formula) :
    Sat R v x (rule M i (guarded M p)) ↔ Sat R v x (rule M i p) := by
  unfold rule
  rw [sat_impl, sat_impl]
  have hl := guarded_lhs R v x M i p
  have hr := guarded_rhs R v x M i p
  exact ⟨fun h ha => hr.mp (h (hl.mpr ha)), fun h ha => hr.mpr (h (hl.mp ha))⟩

theorem guarded_program (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) (P : Program) (p : Formula) :
    Sat R v x (program M P (guarded M p)) ↔ Sat R v x (program M P p) := by
  rw [sat_program, sat_program]
  exact ⟨fun h i hi => (guarded_rule R v x M i p).mp (h i hi),
    fun h i hi => (guarded_rule R v x M i p).mpr (h i hi)⟩

-- Critical positive-direction bridge: only the track worlds within radius
-- three have to agree. Ground subformulas can inspect arbitrarily far away.
theorem program_local_tracks (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (p q : Formula)
    (h : ∀ y, Within R 3 x y → Sat R v y (tracks M) → (Sat R v y p ↔ Sat R v y q)) :
    Sat R v x (program M P p) ↔ Sat R v x (program M P q) := by
  have hl : ∀ n : Nat, ∀ y, Within R 3 x y →
      (Sat R v y (guarded M p) ↔ Sat R v y (guarded M q)) := by
    intro n y hy
    constructor
    · intro hp; exact ⟨hp.1, (h y hy hp.1).mp hp.2⟩
    · intro hq; exact ⟨hq.1, (h y hy hq.1).mpr hq.2⟩
  have he := subst_local R v (fun _ => guarded M p) (fun _ => guarded M q)
    (program M P (var 0)) 3 x (bound_program M P 0) hl
  simp only [subst_program] at he
  have he' : Sat R v x (program M P (guarded M p)) ↔ Sat R v x (program M P (guarded M q)) := he
  exact (guarded_program R v x M P p).symm.trans (he'.trans (guarded_program R v x M P q))

end KCounter.Occurrence
