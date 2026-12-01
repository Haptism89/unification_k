module

public import KCounter.GroundSelector

/-! Finite Boolean/modal expressions and the exact agreement guard. -/
@[expose] public section

namespace KCounter

open Formula GroundSelector
universe u
variable {W : Type u}

def andList : List Formula → Formula
  | [] => top
  | a :: as => conj a (andList as)

theorem ground_andList (as : List Formula) :
    (∀ a, a ∈ as → Ground a) → Ground (andList as) := by
  induction as with
  | nil => intro _; exact True.intro
  | cons a as ih =>
    intro h
    exact ⟨h a (by simp), ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))⟩

theorem sat_andList (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (as : List Formula) : Sat R v x (andList as) ↔ ∀ a, a ∈ as → Sat R v x a := by
  induction as with
  | nil =>
    constructor
    · intro _ a ha; simp at ha
    · intro _; exact sat_top R v x
  | cons a as ih =>
    change (Sat R v x a ∧ Sat R v x (andList as)) ↔
      ∀ b, b ∈ a :: as → Sat R v x b
    constructor
    · intro h b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.1
      · exact (ih.mp h.2) b hb
    · intro h
      exact ⟨h a (by simp), ih.mpr (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))⟩

theorem path_append {R : W → W → Prop} {n : Nat} {x y : W}
    (p : Path R n x y) : ∀ {m : Nat} {z : W}, Path R m y z → Path R (n + m) x z := by
  induction p with
  | nil _ =>
    intro m z q
    simpa only [Nat.zero_add] using q
  | cons h _ ih =>
    intro m z q
    simpa only [Nat.succ_add] using Path.cons h (ih q)

theorem within_mono {R : W → W → Prop} {d e : Nat} {x y : W}
    (h : d ≤ e) (p : Within R d x y) : Within R e x y := by
  obtain ⟨n, hn, hp⟩ := p
  exact ⟨n, Nat.le_trans hn h, hp⟩

theorem within_append {R : W → W → Prop} {d e : Nat} {x y z : W}
    (p : Within R d x y) (q : Within R e y z) : Within R (d + e) x z := by
  obtain ⟨n, hn, hp⟩ := p
  obtain ⟨m, hm, hq⟩ := q
  exact ⟨n+m, Nat.add_le_add hn hm, path_append hp hq⟩

def boxN : Nat → Formula → Formula
  | 0, a => a
  | n+1, a => box (boxN n a)

theorem sat_boxN (R : W → W → Prop) (v : Nat → W → Prop) (n : Nat)
    (a : Formula) : ∀ x : W,
    Sat R v x (boxN n a) ↔ ∀ y, Path R n x y → Sat R v y a := by
  induction n with
  | zero =>
    intro x
    constructor
    · intro h y hp
      cases hp with
      | nil => exact h
    · intro h
      exact h x (Path.nil x)
  | succ n ih =>
    intro x
    change Sat R v x (box (boxN n a)) ↔ _
    rw [sat_box]
    constructor
    · intro h z hp
      cases hp with
      | cons hxy hyz => exact (ih _).mp (h _ hxy) _ hyz
    · intro h y hxy
      apply (ih y).mpr
      intro z hyz
      exact h z (Path.cons hxy hyz)

-- All lengths from 0 through d, inclusive. No transitivity assumption.
def allWithin (d : Nat) (a : Formula) : Formula :=
  andList ((List.range (d+1)).map (fun n => boxN n a))

theorem sat_allWithin (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (d : Nat) (a : Formula) : Sat R v x (allWithin d a) ↔
      ∀ y, Within R d x y → Sat R v y a := by
  unfold allWithin
  rw [sat_andList]
  constructor
  · intro h y hy
    obtain ⟨n, hn, hp⟩ := hy
    have hm : boxN n a ∈ (List.range (d+1)).map (fun k => boxN k a) :=
      List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
    exact (sat_boxN R v n a x).mp (h _ hm) y hp
  · intro h f hf
    rcases List.mem_map.mp hf with ⟨n, hn, rfl⟩
    apply (sat_boxN R v n a x).mpr
    intro y hp
    exact h y ⟨n, Nat.le_of_lt_succ (List.mem_range.mp hn), hp⟩

def agree (U p : Formula) (d : Nat) : Formula :=
  disj (allWithin d (impl U p)) (allWithin d (impl U (neg p)))

theorem sat_agree (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (U p : Formula) (d : Nat) (hx : Sat R v x U) :
    Sat R v x (agree U p d) ↔
      ∀ y, Within R d x y → Sat R v y U → (Sat R v x p ↔ Sat R v y p) := by
  classical
  unfold agree
  rw [sat_disj, sat_allWithin, sat_allWithin]
  constructor
  · intro h y hy hUy
    rcases h with hp | hn
    · have hpx := (sat_impl R v x U p).mp (hp x (within_refl R d x)) hx
      have hpy := (sat_impl R v y U p).mp (hp y hy) hUy
      exact ⟨fun _ => hpy, fun _ => hpx⟩
    · have hnx : ¬ Sat R v x p :=
        (sat_impl R v x U (neg p)).mp (hn x (within_refl R d x)) hx
      have hny : ¬ Sat R v y p := (sat_impl R v y U (neg p)).mp (hn y hy) hUy
      exact ⟨fun hp => False.elim (hnx hp), fun hp => False.elim (hny hp)⟩
  · intro h
    by_cases hp : Sat R v x p
    · apply Or.inl
      intro y hy
      exact (sat_impl R v y U p).mpr (fun hUy => (h y hy hUy).mp hp)
    · apply Or.inr
      intro y hy
      exact (sat_impl R v y U (neg p)).mpr (fun hUy hpy => hp ((h y hy hUy).mpr hpy))

theorem hubEdge_within {R : W → W → Prop} {v : Nat → W → Prop}
    {U : Formula} {x y : W} (h : HubEdge R v U x y) : Within R 4 x y := by
  obtain ⟨_, n, hn, hp⟩ := h
  have hle : n ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> decide
  exact ⟨n, hle, hp⟩

theorem agree8_agrees2 (R : W → W → Prop) (v : Nat → W → Prop)
    (U p : Formula) (x : W) (hx : Sat R v x U)
    (ha : Sat R v x (agree U p 8)) :
    Selector.Agrees2 (HubEdge R v U) (fun y => Sat R v y p) x := by
  have h := (sat_agree R v x U p 8 hx).mp ha
  constructor
  · intro y hy
    exact h y (within_mono (by decide : 4 ≤ 8) (hubEdge_within hy)) hy.1
  · intro y z hy hz
    exact h z (within_append (hubEdge_within hy) (hubEdge_within hz)) hz.1

end KCounter
