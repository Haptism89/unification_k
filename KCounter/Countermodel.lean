module

public import KCounter.Compression

/-! Concrete countable Kripke countermodel. The carrier contains all
    configurations and all marker naturals, but the hub sees exactly the
    reachable configuration records. Out-of-range records have a fallback
    type and extra marker vertices cannot satisfy any of the intended tags.
    No finiteness, computability or decidability of the reachable set is used. -/
@[expose] public section

namespace KCounter.Countermodel
open Formula Machine Codes Simulation GroundSelector ReductionInput Compression

inductive Main where
  | hub
  | one (n : Nat)
  | two (n : Nat)
  | recordNode (c : Config)
  deriving DecidableEq, Repr

abbrev World := Sum Main Nat
abbrev main (w : Main) : World := Sum.inl w
abbrev mark (n : Nat) : World := Sum.inr n
abbrev root : World := main .hub
abbrev t1 (n : Nat) : World := main (.one n)
abbrev t2 (n : Nat) : World := main (.two n)
abbrev recWorld (c : Config) : World := main (.recordNode c)

def idx (M : Nat) : Main → Nat
  | .hub => 0
  | .one _ => 1
  | .two _ => 2
  | .recordNode c => if c.state+3 < M then c.state+3 else 3

inductive DataEdge (P : Program) (a : Config) : Main → Main → Prop where
  | rootRec (c : Config) : Reach P a c → DataEdge P a .hub (.recordNode c)
  | rec1 (c : Config) : DataEdge P a (.recordNode c) (.one c.first)
  | rec2 (c : Config) : DataEdge P a (.recordNode c) (.two c.second)
  | back1 (n : Nat) : DataEdge P a (.one n) .hub
  | back2 (n : Nat) : DataEdge P a (.two n) .hub
  | pred1 (n : Nat) : DataEdge P a (.one (n+1)) (.one n)
  | pred2 (n : Nat) : DataEdge P a (.two (n+1)) (.two n)

inductive Edge (M : Nat) (P : Program) (a : Config) : World → World → Prop where
  | data {x y : Main} : DataEdge P a x y → Edge M P a (main x) (main y)
  | anchor (x : Main) : Edge M P a (main x) (mark M)
  | marker (x : Main) : Edge M P a (main x) (mark (idx M x))
  | down (n : Nat) : Edge M P a (mark (n+1)) (mark n)

-- Keeping a single concrete interpretation abbreviation makes all
-- subsequent statements about actual formulas, not proxy predicates.
abbrev Holds (M : Nat) (P : Program) (a : Config) (v : Nat → World → Prop)
    (w : World) (f : Formula) : Prop := Sat (Edge M P a) v w f

variable {M : Nat} {P : Program} {a : Config} {v : Nat → World → Prop}

theorem idx_lt (hM : 4 ≤ M) (x : Main) : idx M x < M := by
  cases x with
  | hub => change 0 < M; omega
  | one _ => change 1 < M; omega
  | two _ => change 2 < M; omega
  | recordNode c =>
    change (if c.state+3 < M then c.state+3 else 3) < M
    split_ifs <;> omega

theorem idx_record (c : Config) (hc : c.state+3 < M) : idx M (.recordNode c) = c.state+3 := by
  simp [idx, hc]

theorem marker_edge {n : Nat} {y : World} (h : Edge M P a (mark n) y) :
    ∃ k, n = k+1 ∧ y = mark k := by
  cases h with
  | down k => exact ⟨k,rfl,rfl⟩

theorem main_edge {x : Main} {y : World} (h : Edge M P a (main x) y) :
    (∃ z, y = main z ∧ DataEdge P a x z) ∨ y = mark M ∨ y = mark (idx M x) := by
  cases h with
  | data h => exact Or.inl ⟨_,rfl,h⟩
  | anchor => exact Or.inr (Or.inl rfl)
  | marker => exact Or.inr (Or.inr rfl)

theorem marker_path_bound (k : Nat) : ∀ n y,
    Path (Edge M P a) k (mark n) y → k ≤ n := by
  induction k with
  | zero => intro n y _; omega
  | succ k ih =>
    intro n y hp
    cases hp with
    | cons h ht =>
      obtain ⟨j,hj,rfl⟩ := marker_edge h
      have hh := ih j y ht
      omega

theorem marker_path_exists (k : Nat) : ∀ n, k ≤ n →
    ∃ y, Path (Edge M P a) k (mark n) y := by
  induction k with
  | zero => intro n _; exact ⟨mark n, Path.nil _⟩
  | succ k ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨y,hy⟩ := ih n (by omega)
      exact ⟨y, Path.cons (Edge.down n) hy⟩

theorem marker_height (n k : Nat) :
    Holds M P a v (mark n) (diaN k top) ↔ k ≤ n := by
  constructor
  · intro h
    obtain ⟨y,hp,_⟩ := (sat_diaN (Edge M P a) v k top (mark n)).mp h
    exact marker_path_bound k n y hp
  · intro h
    obtain ⟨y,hy⟩ := marker_path_exists (M := M) (P := P) (a := a) k n h
    exact (sat_diaN (Edge M P a) v k top (mark n)).mpr ⟨y,hy,sat_top _ _ _⟩

theorem marker_beta (n j : Nat) : Holds M P a v (mark n) (beta j) ↔ n = j := by
  change (Holds M P a v (mark n) (diaN j top) ∧
    ¬ Holds M P a v (mark n) (diaN (j+1) top)) ↔ n = j
  rw [marker_height, marker_height]
  omega

theorem main_height (x : Main) (k : Nat) (hk : k ≤ M) :
    Holds M P a v (main x) (diaN (k+1) top) := by
  obtain ⟨y,hy⟩ := marker_path_exists (M := M) (P := P) (a := a) k M hk
  exact (sat_diaN (Edge M P a) v (k+1) top (main x)).mpr
    ⟨y,Path.cons (Edge.anchor x) hy,sat_top _ _ _⟩

theorem main_not_beta (x : Main) (j : Nat) (hj : j ≤ M) :
    ¬ Holds M P a v (main x) (beta j) := by
  intro h
  exact h.2 (main_height x j hj)

theorem marker_not_tag (n j : Nat) (hj : j < M) :
    ¬ Holds M P a v (mark n) (tag M j) := by
  intro h
  have hlong : M+1 ≤ n := (marker_height n (M+1)).mp h.1
  obtain ⟨y,hy,hbeta⟩ := h.2.1
  obtain ⟨k,hk,rfl⟩ := marker_edge hy
  have he := (marker_beta k j).mp hbeta
  omega

theorem main_own_tag (hM : 4 ≤ M) (x : Main) :
    Holds M P a v (main x) (tag M (idx M x)) := by
  refine ⟨main_height x M (Nat.le_refl M), ⟨mark (idx M x), Edge.marker x,
    (marker_beta _ _).mpr rfl⟩, ?_⟩
  intro h
  change Holds M P a v (main x) (orList ((List.range (idx M x)).map (fun i => dia (beta i)))) at h
  obtain ⟨f,hf,hs⟩ := (sat_orList (Edge M P a) v (main x) _).mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have hjlt := List.mem_range.mp hj
  have hjM : j < M := Nat.lt_trans hjlt (idx_lt hM x)
  obtain ⟨y,hy,hb⟩ := hs
  rcases main_edge hy with ⟨z,rfl,_⟩ | rfl | rfl
  · exact main_not_beta z j (Nat.le_of_lt hjM) hb
  · have he := (marker_beta M j).mp hb
    omega
  · have he := (marker_beta (idx M x) j).mp hb
    omega

theorem main_tag_iff (hM : 4 ≤ M) (x : Main) (j : Nat) :
    Holds M P a v (main x) (tag M j) ↔ idx M x = j := by
  classical
  constructor
  · intro h
    by_contra hn
    exact tag_disjoint (Edge M P a) v (main x) M (idx M x) j hn (main_own_tag hM x) h
  · intro h
    rw [← h]
    exact main_own_tag hM x

-- The three auxiliary indices have no record aliases, even for
-- configurations outside the program's state bound.
theorem hub_exact (hM : 4 ≤ M) (w : World) : Holds M P a v w (hub M) ↔ w = root := by
  cases w with
  | inr n =>
    constructor
    · intro h; exact False.elim (marker_not_tag n 0 (by omega) h)
    · intro h; cases h
  | inl x =>
    rw [hub, main_tag_iff hM]
    cases x with
    | hub => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | one n =>
      constructor
      · intro h; change 1 = 0 at h; omega
      · intro h; cases h
    | two n =>
      constructor
      · intro h; change 2 = 0 at h; omega
      · intro h; cases h
    | recordNode c =>
      constructor
      · intro h
        change (if c.state+3 < M then c.state+3 else 3) = 0 at h
        split at h <;> omega
      · intro h; cases h

theorem track1_exact (hM : 4 ≤ M) (w : World) : Holds M P a v w (track1 M) ↔
    ∃ n, w = t1 n := by
  constructor
  · intro h
    cases w with
    | inr n => exact False.elim (marker_not_tag n 1 (by omega) h.1)
    | inl x =>
      have hi := (main_tag_iff hM x 1).mp h.1
      cases x with
      | hub => change 0 = 1 at hi; omega
      | one n => exact ⟨n,rfl⟩
      | two n => change 2 = 1 at hi; omega
      | recordNode c =>
        change (if c.state+3 < M then c.state+3 else 3) = 1 at hi
        split at hi <;> omega
  · rintro ⟨n,rfl⟩
    exact ⟨main_own_tag hM (.one n), root, Edge.data (DataEdge.back1 n), (hub_exact hM root).mpr rfl⟩

theorem track2_exact (hM : 4 ≤ M) (w : World) : Holds M P a v w (track2 M) ↔
    ∃ n, w = t2 n := by
  constructor
  · intro h
    cases w with
    | inr n => exact False.elim (marker_not_tag n 2 (by omega) h.1)
    | inl x =>
      have hi := (main_tag_iff hM x 2).mp h.1
      cases x with
      | hub => change 0 = 2 at hi; omega
      | one n => change 1 = 2 at hi; omega
      | two n => exact ⟨n,rfl⟩
      | recordNode c =>
        change (if c.state+3 < M then c.state+3 else 3) = 2 at hi
        split at hi <;> omega
  · rintro ⟨n,rfl⟩
    exact ⟨main_own_tag hM (.two n), root, Edge.data (DataEdge.back2 n), (hub_exact hM root).mpr rfl⟩

theorem edge_11 (n k : Nat) : Edge M P a (t1 n) (t1 k) ↔ n = k+1 := by
  constructor
  · intro h
    cases h with
    | data h => cases h; rfl
  · intro h; subst n; exact Edge.data (DataEdge.pred1 k)

theorem edge_22 (n k : Nat) : Edge M P a (t2 n) (t2 k) ↔ n = k+1 := by
  constructor
  · intro h
    cases h with
    | data h => cases h; rfl
  · intro h; subst n; exact Edge.data (DataEdge.pred2 k)

theorem edge_record1 (c : Config) (n : Nat) : Edge M P a (recWorld c) (t1 n) ↔ n = c.first := by
  constructor
  · intro h; cases h with | data h => cases h; rfl
  · intro h; subst n; exact Edge.data (DataEdge.rec1 c)

theorem edge_record2 (c : Config) (n : Nat) : Edge M P a (recWorld c) (t2 n) ↔ n = c.second := by
  constructor
  · intro h; cases h with | data h => cases h; rfl
  · intro h; subst n; exact Edge.data (DataEdge.rec2 c)

-- A hub successor with a record tag is an actual reachable record.
-- The tag of any reachable record is its true state plus three.
theorem reachable_state_bound (P : Program) (a b c : Config) (h : Reach P a c) :
    c.state+3 < typeCount P a b := by
  have hgen : ∀ {d e : Config}, Reach P d e →
      d.state+3 < typeCount P a b → e.state+3 < typeCount P a b := by
    intro d e hde
    induction hde with
    | refl d => intro hd; exact hd
    | cons hs _ ih =>
      intro _
      obtain ⟨i,hi,hfire⟩ := hs
      have hd := (typeCount_instruction P a b i hi).2
      apply ih
      cases hfire <;> exact hd
  exact hgen h (typeCount_endpoints P a b).1

theorem typeCount_ge (P : Program) (a b : Config) : 4 ≤ typeCount P a b := by
  unfold typeCount
  omega

theorem record_successor (b : Config) (s : Nat) (w : World)
    (hR : Edge (typeCount P a b) P a root w)
    (hQ : Holds (typeCount P a b) P a v w (record (typeCount P a b) s))
    (hs : s+3 < typeCount P a b) :
    ∃ c, Reach P a c ∧ c.state = s ∧ w = recWorld c := by
  let M := typeCount P a b
  rcases main_edge hR with ⟨z,rfl,hz⟩ | rfl | rfl
  · cases hz with
    | rootRec c hc =>
      have hi := (main_tag_iff (v := v) (typeCount_ge P a b) (.recordNode c) (s+3)).mp hQ
      rw [idx_record c (reachable_state_bound P a b c hc)] at hi
      exact ⟨c,hc,by omega,rfl⟩
  · exact False.elim (marker_not_tag M (s+3) hs hQ)
  · exact False.elim (marker_not_tag (idx M .hub) (s+3) hs hQ)

-- Numerals have exact interpretations in this particular frame. The
-- general forward simulation deliberately never uses this stronger fact.
theorem num1_exact (hM : 4 ≤ M) (k : Nat) : ∀ w : World,
    Holds M P a v w (n1 M k) ↔ w = t1 k := by
  induction k with
  | zero =>
    intro w
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := (track1_exact hM w).mp h.1
      cases n with
      | zero => rfl
      | succ n =>
        exact False.elim (h.2 ⟨t1 n, (edge_11 (M := M) (P := P) (a := a) _ _).mpr rfl,
          (track1_exact hM _).mpr ⟨n,rfl⟩⟩)
    · intro h; subst w
      refine ⟨(track1_exact hM _).mpr ⟨0,rfl⟩, ?_⟩
      rintro ⟨y,hy,ht⟩
      obtain ⟨n,rfl⟩ := (track1_exact hM y).mp ht
      have he := (edge_11 0 n).mp hy
      omega
  | succ k ih =>
    intro w
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := (track1_exact hM w).mp h.1
      obtain ⟨y,hy,hs⟩ := h.2
      have he := (ih y).mp hs
      subst y
      have hn := (edge_11 n k).mp hy
      rw [hn]
    · intro h; subst w
      exact ⟨(track1_exact hM _).mpr ⟨k+1,rfl⟩,
        t1 k, (edge_11 _ _).mpr rfl, (ih _).mpr rfl⟩

theorem num2_exact (hM : 4 ≤ M) (k : Nat) : ∀ w : World,
    Holds M P a v w (n2 M k) ↔ w = t2 k := by
  induction k with
  | zero =>
    intro w
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := (track2_exact hM w).mp h.1
      cases n with
      | zero => rfl
      | succ n =>
        exact False.elim (h.2 ⟨t2 n, (edge_22 (M := M) (P := P) (a := a) _ _).mpr rfl,
          (track2_exact hM _).mpr ⟨n,rfl⟩⟩)
    · intro h; subst w
      refine ⟨(track2_exact hM _).mpr ⟨0,rfl⟩, ?_⟩
      rintro ⟨y,hy,ht⟩
      obtain ⟨n,rfl⟩ := (track2_exact hM y).mp ht
      have he := (edge_22 0 n).mp hy
      omega
  | succ k ih =>
    intro w
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := (track2_exact hM w).mp h.1
      obtain ⟨y,hy,hs⟩ := h.2
      have he := (ih y).mp hs
      subst y
      have hn := (edge_22 n k).mp hy
      rw [hn]
    · intro h; subst w
      exact ⟨(track2_exact hM _).mpr ⟨k+1,rfl⟩,
        t2 k, (edge_22 _ _).mpr rfl, (ih _).mpr rfl⟩

-- General observation characterization, including arbitrary (nonground)
-- data formulas. Their guards restrict the witnesses to the right tracks.
theorem obs_exact (b : Config) (s : Nat) (f g : Formula)
    (hs : s+3 < typeCount P a b)
    (hf : ∀ w, Holds (typeCount P a b) P a v w f → Holds (typeCount P a b) P a v w (track1 (typeCount P a b)))
    (hg : ∀ w, Holds (typeCount P a b) P a v w g → Holds (typeCount P a b) P a v w (track2 (typeCount P a b))) :
    Holds (typeCount P a b) P a v root (obs (typeCount P a b) s f g) ↔
    ∃ n m, Reach P a ⟨s,n,m⟩ ∧ Holds (typeCount P a b) P a v (t1 n) f ∧ Holds (typeCount P a b) P a v (t2 m) g := by
  let M := typeCount P a b
  have hM := typeCount_ge P a b
  constructor
  · rintro ⟨r,hr,hQ,⟨y,hy,hf'⟩,z,hz,hg'⟩
    obtain ⟨c,hc,hstate,rfl⟩ := record_successor b s r hr hQ hs
    obtain ⟨n,rfl⟩ := (track1_exact hM y).mp (hf y hf')
    obtain ⟨m,rfl⟩ := (track2_exact hM z).mp (hg z hg')
    have hn := (edge_record1 c n).mp hy
    have hm := (edge_record2 c m).mp hz
    cases c with
    | mk st k l =>
      change st = s at hstate
      change n = k at hn
      change m = l at hm
      subst st; subst n; subst m
      exact ⟨k,l,hc,hf',hg'⟩
  · rintro ⟨n,m,hc,hf',hg'⟩
    let c : Config := ⟨s,n,m⟩
    have he : idx M (.recordNode c) = s+3 := idx_record c hs
    have hQ : Holds M P a v (recWorld c) (record M s) := (main_tag_iff hM (.recordNode c) (s+3)).mpr he
    exact ⟨recWorld c, Edge.data (DataEdge.rootRec c hc), hQ,
      ⟨t1 n, Edge.data (DataEdge.rec1 c), hf'⟩, t2 m, Edge.data (DataEdge.rec2 c), hg'⟩

theorem config_exact (b c : Config) (hc : c.state+3 < typeCount P a b) :
    Holds (typeCount P a b) P a v root (config (typeCount P a b) c) ↔ Reach P a c := by
  let M := typeCount P a b
  have hM := typeCount_ge P a b
  cases c with
  | mk s n m =>
    change Holds M P a v root (obs M s (n1 M n) (n2 M m)) ↔ Reach P a ⟨s,n,m⟩
    rw [obs_exact (P := P) (a := a) (v := v) b s (n1 M n) (n2 M m) hc
      (fun w h => num_track _ _ w _ _ h) (fun w h => num_track _ _ w _ _ h)]
    constructor
    · rintro ⟨k,l,hr,hk,hl⟩
      have he := (num1_exact hM n (t1 k)).mp hk
      have hf := (num2_exact hM m (t2 l)).mp hl
      have en : k = n := by simpa [t1, main] using he
      have em : l = m := by simpa [t2, main] using hf
      subst k; subst l; exact hr
    · intro hr
      exact ⟨n,m,hr,(num1_exact hM n _).mpr rfl,(num2_exact hM m _).mpr rfl⟩


theorem L1_at (hM : 4 ≤ M) (p : Formula) (n : Nat) :
    Holds M P a v (t1 n) (L1 M p) ↔ Holds M P a v (t1 n) p :=
  ⟨fun h => h.2, fun h => ⟨(track1_exact hM _).mpr ⟨n,rfl⟩,h⟩⟩

theorem L2_at (hM : 4 ≤ M) (p : Formula) (n : Nat) :
    Holds M P a v (t2 n) (L2 M p) ↔ Holds M P a v (t2 n) p :=
  ⟨fun h => h.2, fun h => ⟨(track2_exact hM _).mpr ⟨n,rfl⟩,h⟩⟩

theorem L1plus_at (hM : 4 ≤ M) (p : Formula) (n : Nat) :
    Holds M P a v (t1 n) (L1plus M p) ↔
    ∃ k, n = k+1 ∧ Holds M P a v (t1 k) p := by
  constructor
  · intro h
    obtain ⟨y,hy,hs⟩ := h.2
    obtain ⟨k,rfl⟩ := (track1_exact hM y).mp hs.1
    exact ⟨k,(edge_11 n k).mp hy,hs.2⟩
  · rintro ⟨k,rfl,hk⟩
    exact ⟨(track1_exact hM _).mpr ⟨k+1,rfl⟩, t1 k,
      (edge_11 _ _).mpr rfl,(L1_at hM p k).mpr hk⟩

theorem L2plus_at (hM : 4 ≤ M) (p : Formula) (n : Nat) :
    Holds M P a v (t2 n) (L2plus M p) ↔
    ∃ k, n = k+1 ∧ Holds M P a v (t2 k) p := by
  constructor
  · intro h
    obtain ⟨y,hy,hs⟩ := h.2
    obtain ⟨k,rfl⟩ := (track2_exact hM y).mp hs.1
    exact ⟨k,(edge_22 n k).mp hy,hs.2⟩
  · rintro ⟨k,rfl,hk⟩
    exact ⟨(track2_exact hM _).mpr ⟨k+1,rfl⟩, t2 k,
      (edge_22 _ _).mpr rfl,(L2_at hM p k).mpr hk⟩

theorem zero1_at (hM : 4 ≤ M) (n : Nat) :
    Holds M P a v (t1 n) (n1 M 0) ↔ n = 0 := by
  rw [num1_exact hM]
  constructor
  · intro h; simpa [t1, main] using h
  · intro h; rw [h]

theorem zero2_at (hM : 4 ≤ M) (n : Nat) :
    Holds M P a v (t2 n) (n2 M 0) ↔ n = 0 := by
  rw [num2_exact hM]
  constructor
  · intro h; simpa [t2, main] using h
  · intro h; rw [h]

-- Observation identities for the five possible pairs of guarded tests.
-- Each of these identities quantifies over arbitrary substituted formulas.
theorem obs_plain (b : Config) (s : Nat) (p : Formula) (hs : s+3 < typeCount P a b) :
    let M := typeCount P a b
    Holds M P a v root (obs M s (L1 M p) (L2 M p)) ↔
    ∃ n m, Reach P a ⟨s,n,m⟩ ∧ Holds M P a v (t1 n) p ∧ Holds M P a v (t2 m) p := by
  dsimp only
  rw [obs_exact (P := P) (a := a) (v := v) b s
    (L1 (typeCount P a b) p) (L2 (typeCount P a b) p) hs
    (fun _ h => h.1) (fun _ h => h.1)]
  simp only [L1_at (typeCount_ge P a b), L2_at (typeCount_ge P a b)]

theorem obs_plus1 (b : Config) (s : Nat) (p : Formula) (hs : s+3 < typeCount P a b) :
    let M := typeCount P a b
    Holds M P a v root (obs M s (L1plus M p) (L2 M p)) ↔
    ∃ n m, Reach P a ⟨s,n+1,m⟩ ∧ Holds M P a v (t1 n) p ∧ Holds M P a v (t2 m) p := by
  dsimp only
  rw [obs_exact (P := P) (a := a) (v := v) b s
    (L1plus (typeCount P a b) p) (L2 (typeCount P a b) p) hs
    (fun _ h => h.1) (fun _ h => h.1)]
  simp only [L1plus_at (typeCount_ge P a b), L2_at (typeCount_ge P a b)]
  constructor
  · rintro ⟨n,m,hr,⟨k,rfl,hk⟩,hm⟩
    exact ⟨k,m,hr,hk,hm⟩
  · rintro ⟨n,m,hr,hn,hm⟩
    exact ⟨n+1,m,hr,⟨n,rfl,hn⟩,hm⟩

theorem obs_plus2 (b : Config) (s : Nat) (p : Formula) (hs : s+3 < typeCount P a b) :
    let M := typeCount P a b
    Holds M P a v root (obs M s (L1 M p) (L2plus M p)) ↔
    ∃ n m, Reach P a ⟨s,n,m+1⟩ ∧ Holds M P a v (t1 n) p ∧ Holds M P a v (t2 m) p := by
  dsimp only
  rw [obs_exact (P := P) (a := a) (v := v) b s
    (L1 (typeCount P a b) p) (L2plus (typeCount P a b) p) hs
    (fun _ h => h.1) (fun _ h => h.1)]
  simp only [L1_at (typeCount_ge P a b), L2plus_at (typeCount_ge P a b)]
  constructor
  · rintro ⟨n,m,hr,hn,k,rfl,hk⟩
    exact ⟨n,k,hr,hn,hk⟩
  · rintro ⟨n,m,hr,hn,hm⟩
    exact ⟨n,m+1,hr,hn,m,rfl,hm⟩

theorem obs_zero1 (b : Config) (s : Nat) (p : Formula) (hs : s+3 < typeCount P a b) :
    let M := typeCount P a b
    Holds M P a v root (obs M s (n1 M 0) (L2 M p)) ↔
    ∃ m, Reach P a ⟨s,0,m⟩ ∧ Holds M P a v (t2 m) p := by
  dsimp only
  rw [obs_exact (P := P) (a := a) (v := v) b s
    (n1 (typeCount P a b) 0) (L2 (typeCount P a b) p) hs
    (fun w h => num_track _ _ w _ _ h) (fun _ h => h.1)]
  simp only [zero1_at (typeCount_ge P a b), L2_at (typeCount_ge P a b)]
  constructor
  · rintro ⟨n,m,hr,rfl,hm⟩; exact ⟨m,hr,hm⟩
  · rintro ⟨m,hr,hm⟩; exact ⟨0,m,hr,rfl,hm⟩

theorem obs_zero2 (b : Config) (s : Nat) (p : Formula) (hs : s+3 < typeCount P a b) :
    let M := typeCount P a b
    Holds M P a v root (obs M s (L1 M p) (n2 M 0)) ↔
    ∃ n, Reach P a ⟨s,n,0⟩ ∧ Holds M P a v (t1 n) p := by
  dsimp only
  rw [obs_exact (P := P) (a := a) (v := v) b s
    (L1 (typeCount P a b) p) (n2 (typeCount P a b) 0) hs
    (fun _ h => h.1) (fun w h => num_track _ _ w _ _ h)]
  simp only [L1_at (typeCount_ge P a b), zero2_at (typeCount_ge P a b)]
  constructor
  · rintro ⟨n,m,hr,hn,rfl⟩; exact ⟨n,hr,hn⟩
  · rintro ⟨n,hr,hn⟩; exact ⟨n,0,hr,hn,rfl⟩

theorem rule_at_root (b : Config) (p : Formula) (i : Instr) (hi : i ∈ P) :
    Holds (typeCount P a b) P a v root (rule (typeCount P a b) i p) := by
  let M := typeCount P a b
  obtain ⟨hs,ht⟩ := typeCount_instruction P a b i hi
  apply (sat_impl _ _ _ _ _).mpr
  cases i with
  | mk s t act =>
    cases act with
    | inc1 =>
      intro h
      obtain ⟨n,m,hr,hn,hm⟩ := (obs_plain b s p hs).mp h
      exact (obs_plus1 b t p ht).mpr ⟨n,m,reachable_closed hr ⟨_,hi,Fires.inc1 s t n m⟩,hn,hm⟩
    | dec1 =>
      intro h
      obtain ⟨n,m,hr,hn,hm⟩ := (obs_plus1 b s p hs).mp h
      exact (obs_plain b t p ht).mpr ⟨n,m,reachable_closed hr ⟨_,hi,Fires.dec1 s t n m⟩,hn,hm⟩
    | zero1 =>
      intro h
      obtain ⟨m,hr,hm⟩ := (obs_zero1 b s p hs).mp h
      exact (obs_zero1 b t p ht).mpr ⟨m,reachable_closed hr ⟨_,hi,Fires.zero1 s t m⟩,hm⟩
    | inc2 =>
      intro h
      obtain ⟨n,m,hr,hn,hm⟩ := (obs_plain b s p hs).mp h
      exact (obs_plus2 b t p ht).mpr ⟨n,m,reachable_closed hr ⟨_,hi,Fires.inc2 s t n m⟩,hn,hm⟩
    | dec2 =>
      intro h
      obtain ⟨n,m,hr,hn,hm⟩ := (obs_plus2 b s p hs).mp h
      exact (obs_plain b t p ht).mpr ⟨n,m,reachable_closed hr ⟨_,hi,Fires.dec2 s t n m⟩,hn,hm⟩
    | zero2 =>
      intro h
      obtain ⟨n,hr,hn⟩ := (obs_zero2 b s p hs).mp h
      exact (obs_zero2 b t p ht).mpr ⟨n,reachable_closed hr ⟨_,hi,Fires.zero2 s t n⟩,hn⟩

theorem program_at_root (b : Config) (p : Formula) :
    Holds (typeCount P a b) P a v root (program (typeCount P a b) P p) := by
  apply (sat_program _ _ _ _ _ _).mpr
  intro i hi
  exact rule_at_root b p i hi

theorem agree_at_root (hM : 4 ≤ M) (p : Formula) (d : Nat) :
    Holds M P a v root (agree (hub M) p d) := by
  have hu : Holds M P a v root (hub M) := (hub_exact hM root).mpr rfl
  apply (sat_agree _ _ root (hub M) p d hu).mpr
  intro y _ hy
  have he := (hub_exact hM y).mp hy
  subst y
  exact Iff.rfl

theorem refute_instanceOne (b : Config) (p : Formula) (hn : ¬ Reach P a b) :
    ¬ Holds (typeCount P a b) P a v root (instanceOne (typeCount P a b) P a b p) := by
  let M := typeCount P a b
  have hM := typeCount_ge P a b
  intro h
  have hbad : Holds M P a v root (config M b) := (sat_impl _ _ _ _ _).mp h
    ⟨(hub_exact hM root).mpr rfl,
      (config_exact b a (typeCount_endpoints P a b).1).mpr (Reach.refl a),
      program_at_root b p, agree_at_root hM p 8, sat_top _ _ _⟩
  exact hn ((config_exact b b (typeCount_endpoints P a b).2).mp hbad)

theorem refute_instanceTwo (b : Config) (p q : Formula) (hn : ¬ Reach P a b) :
    ¬ Holds (typeCount P a b) P a v root (instanceTwo (typeCount P a b) P a b p q) := by
  let M := typeCount P a b
  have hM := typeCount_ge P a b
  intro h
  have hbad : Holds M P a v root (config M b) := (sat_impl _ _ _ _ _).mp h
    ⟨(hub_exact hM root).mpr rfl,
      (config_exact b a (typeCount_endpoints P a b).1).mpr (Reach.refl a),
      program_at_root b p, agree_at_root hM p 4, agree_at_root hM q 4, sat_top _ _ _⟩
  exact hn ((config_exact b b (typeCount_endpoints P a b).2).mp hbad)

-- World is in Type 0. This is sufficient for ordinary K (in particular,
-- all finite frames inhabit Type 0). The positive theorem is universe
-- polymorphic; the exact iff below uses the same fixed universe on both sides.
theorem unifiable_one_reach (P : Program) (a b : Config) (h : Unifiable.{0} (inputOne P a b)) :
    Reach P a b := by
  classical
  by_contra hn
  obtain ⟨s,hs⟩ := h
  rw [subst_inputOne] at hs
  exact refute_instanceOne (v := fun _ _ => False) b (s 0) hn
    (hs World (Edge (typeCount P a b) P a) (fun _ _ => False) root)

theorem unifiable_two_reach (P : Program) (a b : Config) (h : Unifiable.{0} (inputTwo P a b)) :
    Reach P a b := by
  classical
  by_contra hn
  obtain ⟨s,hs⟩ := h
  rw [subst_inputTwo] at hs
  exact refute_instanceTwo (v := fun _ _ => False) b (s 0) (s 1) hn
    (hs World (Edge (typeCount P a b) P a) (fun _ _ => False) root)

theorem reach_iff_unifiable_one (P : Program) (a b : Config) :
    Reach P a b ↔ Unifiable.{0} (inputOne P a b) := by
  constructor
  · intro h
    obtain ⟨s,_,hs⟩ := reach_unifiable_one.{0} h
    exact ⟨s,hs⟩
  · exact unifiable_one_reach P a b

end KCounter.Countermodel
