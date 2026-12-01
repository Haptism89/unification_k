module

public import KCounter.ModalLists
public import KCounter.Machine

/-! Concrete, parameter-free ground codes. Realizability in the marker-chain
    extension is intentionally separated from universal disjointness. -/
@[expose] public section

namespace KCounter.Codes

open Formula GroundSelector Machine
universe u
variable {W : Type u}

def beta (j : Nat) : Formula := conj (diaN j top) (neg (diaN (j+1) top))
def lowerMarkers (j : Nat) : Formula := orList ((List.range j).map (fun i => dia (beta i)))
def tag (M j : Nat) : Formula :=
  conj (diaN (M+1) top) (conj (dia (beta j)) (neg (lowerMarkers j)))

theorem ground_beta (j : Nat) : Ground (beta j) :=
  ⟨ground_diaN j top True.intro, ground_diaN (j+1) top True.intro⟩

theorem ground_lowerMarkers (j : Nat) : Ground (lowerMarkers j) := by
  apply ground_orList
  intro a ha
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  exact ground_beta i

theorem ground_tag (M j : Nat) : Ground (tag M j) :=
  ⟨ground_diaN (M+1) top True.intro, ground_beta j, ground_lowerMarkers j⟩

theorem tag_lt_disjoint (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M i j : Nat) (hij : i < j) : Sat R v x (tag M i) → Sat R v x (tag M j) → False := by
  intro hi hj
  have hpos : Sat R v x (dia (beta i)) := hi.2.1
  have hneg : ¬ Sat R v x (lowerMarkers j) := hj.2.2
  apply hneg
  apply (sat_orList R v x _).mpr
  exact ⟨dia (beta i), List.mem_map.mpr ⟨i, List.mem_range.mpr hij, rfl⟩, hpos⟩

theorem tag_disjoint (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M i j : Nat) (hij : i ≠ j) : Sat R v x (tag M i) → Sat R v x (tag M j) → False := by
  intro hi hj
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact tag_lt_disjoint R v x M i j h hi hj
  · exact hij h
  · exact tag_lt_disjoint R v x M j i h hj hi

-- M counts all raw types, including 3 auxiliary types. Choosing M large
-- enough to realize the states of the finite input is a later obligation.
def hub (M : Nat) : Formula := tag M 0
def track1 (M : Nat) : Formula := conj (tag M 1) (dia (hub M))
def track2 (M : Nat) : Formula := conj (tag M 2) (dia (hub M))
def tracks (M : Nat) : Formula := disj (track1 M) (track2 M)
def record (M s : Nat) : Formula := tag M (s+3)

theorem ground_hub (M : Nat) : Ground (hub M) := ground_tag M 0
theorem ground_track1 (M : Nat) : Ground (track1 M) := ⟨ground_tag M 1, ground_hub M⟩
theorem ground_track2 (M : Nat) : Ground (track2 M) := ⟨ground_tag M 2, ground_hub M⟩
theorem ground_tracks (M : Nat) : Ground (tracks M) := ⟨ground_track1 M, ground_track2 M⟩
theorem ground_record (M s : Nat) : Ground (record M s) := ground_tag M (s+3)

theorem track_disjoint (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) :
    Sat R v x (track1 M) → Sat R v x (track2 M) → False := by
  intro h1 h2
  exact tag_disjoint R v x M 1 2 (by decide) h1.1 h2.1

theorem tracks_not_hub (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) :
    Sat R v x (tracks M) → Sat R v x (hub M) → False := by
  intro ht hu
  rcases (sat_disj R v x (track1 M) (track2 M)).mp ht with h | h
  · exact tag_disjoint R v x M 1 0 (by decide) h.1 hu
  · exact tag_disjoint R v x M 2 0 (by decide) h.1 hu

theorem tracks_return (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M : Nat) :
    Sat R v x (tracks M) → ∃ y, R x y ∧ Sat R v y (hub M) := by
  intro ht
  rcases (sat_disj R v x (track1 M) (track2 M)).mp ht with h | h
  · exact h.2
  · exact h.2

def num (T : Formula) : Nat → Formula
  | 0 => conj T (neg (dia T))
  | n+1 => conj T (dia (num T n))

theorem ground_num (T : Formula) (hT : Ground T) (n : Nat) : Ground (num T n) := by
  induction n with
  | zero => exact ⟨hT, hT⟩
  | succ n ih => exact ⟨hT, ih⟩

theorem num_track (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (T : Formula) (n : Nat) : Sat R v x (num T n) → Sat R v x T := by
  cases n with
  | zero => intro h; exact h.1
  | succ n => intro h; exact h.1

def n1 (M n : Nat) : Formula := num (track1 M) n
def n2 (M n : Nat) : Formula := num (track2 M) n

def obs (M s : Nat) (a b : Formula) : Formula :=
  dia (conj (record M s) (conj (dia a) (dia b)))

def config (M : Nat) (c : Config) : Formula := obs M c.state (n1 M c.first) (n2 M c.second)

theorem ground_obs (M s : Nat) (a b : Formula) (ha : Ground a) (hb : Ground b) :
    Ground (obs M s a b) := ⟨ground_record M s, ha, hb⟩

theorem ground_config (M : Nat) (c : Config) : Ground (config M c) :=
  ground_obs M c.state _ _ (ground_num _ (ground_track1 M) _) (ground_num _ (ground_track2 M) _)

-- Local replacement at every possible record successor; no uniqueness of
-- records or of numeric witnesses is assumed in this congruence.
theorem obs_congr (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M s : Nat) (a a' b b' : Formula)
    (ha : ∀ y, Sat R v y a ↔ Sat R v y a')
    (hb : ∀ y, Sat R v y b ↔ Sat R v y b') :
    Sat R v x (obs M s a b) ↔ Sat R v x (obs M s a' b') := by
  constructor
  · intro h
    rcases h with ⟨r, hr, hQ, ⟨y, hry, hy⟩, z, hrz, hz⟩
    exact ⟨r, hr, hQ, ⟨y, hry, (ha y).mp hy⟩, z, hrz, (hb z).mp hz⟩
  · intro h
    rcases h with ⟨r, hr, hQ, ⟨y, hry, hy⟩, z, hrz, hz⟩
    exact ⟨r, hr, hQ, ⟨y, hry, (ha y).mpr hy⟩, z, hrz, (hb z).mpr hz⟩

def select (M n m : Nat) : Formula := disj (n1 M n) (n2 M m)
def L1 (M : Nat) (p : Formula) : Formula := conj (track1 M) p
def L2 (M : Nat) (p : Formula) : Formula := conj (track2 M) p
def L1plus (M : Nat) (p : Formula) : Formula := conj (track1 M) (dia (L1 M p))
def L2plus (M : Nat) (p : Formula) : Formula := conj (track2 M) (dia (L2 M p))

theorem ground_select (M n m : Nat) : Ground (select M n m) :=
  ⟨ground_num _ (ground_track1 M) n, ground_num _ (ground_track2 M) m⟩

theorem select_tracks (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M n m : Nat) :
    Sat R v x (select M n m) → Sat R v x (tracks M) := by
  intro h
  apply (sat_disj R v x (track1 M) (track2 M)).mpr
  rcases (sat_disj R v x (n1 M n) (n2 M m)).mp h with h | h
  · exact Or.inl (num_track R v x _ n h)
  · exact Or.inr (num_track R v x _ m h)

theorem select_L1 (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M n m : Nat) :
    Sat R v x (L1 M (select M n m)) ↔ Sat R v x (n1 M n) := by
  constructor
  · intro h
    rcases (sat_disj R v x (n1 M n) (n2 M m)).mp h.2 with hn | hm
    · exact hn
    · exact False.elim (track_disjoint R v x M h.1 (num_track R v x _ m hm))
  · intro hn
    exact ⟨num_track R v x _ n hn, (sat_disj R v x (n1 M n) (n2 M m)).mpr (Or.inl hn)⟩

theorem select_L2 (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M n m : Nat) :
    Sat R v x (L2 M (select M n m)) ↔ Sat R v x (n2 M m) := by
  constructor
  · intro h
    rcases (sat_disj R v x (n1 M n) (n2 M m)).mp h.2 with hn | hm
    · exact False.elim (track_disjoint R v x M (num_track R v x _ n hn) h.1)
    · exact hm
  · intro hm
    exact ⟨num_track R v x _ m hm, (sat_disj R v x (n1 M n) (n2 M m)).mpr (Or.inr hm)⟩

theorem select_L1plus (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M n m : Nat) :
    Sat R v x (L1plus M (select M n m)) ↔ Sat R v x (n1 M (n+1)) := by
  constructor
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (select_L1 R v y M n m).mp hy⟩
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (select_L1 R v y M n m).mpr hy⟩

theorem select_L2plus (R : W → W → Prop) (v : Nat → W → Prop) (x : W) (M n m : Nat) :
    Sat R v x (L2plus M (select M n m)) ↔ Sat R v x (n2 M (m+1)) := by
  constructor
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (select_L2 R v y M n m).mp hy⟩
  · intro h
    rcases h.2 with ⟨y, hr, hy⟩
    exact ⟨h.1, y, hr, (select_L2 R v y M n m).mpr hy⟩

end KCounter.Codes
