module

public import KMargins.TwoBit
public import KMargins.Machine

/-! Four independent accessibility relations, numerical patterns, and the
fixed return relation. The source sorts now use the literal recursive
uniform-height definition of manuscript v2, Section 3.2. Exact maximal
height is retained for the distinct monomodal compiler tags. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

inductive Role where
  | g | c | a | s
  deriving DecidableEq, Repr

abbrev F := Formula Role Bool
abbrev Rel (W : Type) := Role → W → W → Prop
abbrev Val (W : Type) := Bool → W → Prop

section HeightBridge
variable {W : Type} (R : W → W → Prop)

/-- If there is a successor, and all successors have maximum path length n,
then the original point has maximum path length n+1. -/
theorem peak_of_all_successors (x : W) (n : Nat)
    (he : ∃ y, R x y) (ha : ∀ y, R x y → Peak R y n) :
    Peak R x (n+1) := by
  obtain ⟨y,hy⟩ := he
  refine ⟨⟨y,hy,(ha y hy).1⟩, ?_⟩
  intro k hk
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨z,hz,hpath⟩ := hk
    have hb := (ha z hz).2 k hpath
    omega
end HeightBridge

namespace Formula
variable {I V W : Type}

def iterDia (i : I) : Nat → Formula I V
  | 0 => top
  | n+1 => dia i (iterDia i n)

def exactHeight (i : I) (n : Nat) : Formula I V :=
  .conj (iterDia i n) (.neg (iterDia i (n+1)))

theorem sat_iterDia (R : I → W → W → Prop) (e : V → W → Prop)
    (i : I) (n : Nat) (x : W) : Sat R e (iterDia i n) x ↔ Path (R i) n x := by
  induction n generalizing x with
  | zero => simp [iterDia, Path]
  | succ n ih => simp only [iterDia, sat_dia, Path, ih]

theorem sat_exactHeight (R : I → W → W → Prop) (e : V → W → Prop)
    (i : I) (n : Nat) (x : W) : Sat R e (exactHeight i n) x ↔ Peak (R i) x n := by
  simp only [exactHeight, Sat, sat_iterDia, peak_iff_exact]

theorem ground_iterDia (i : I) (n : Nat) : Ground (iterDia (V := V) i n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ih

theorem ground_exactHeight (i : I) (n : Nat) : Ground (exactHeight (V := V) i n) :=
  ⟨ground_iterDia i n, ground_iterDia i (n+1)⟩

def allList : List (Formula I V) → Formula I V
  | [] => top
  | A :: As => .conj A (allList As)

theorem sat_allList (R : I → W → W → Prop) (e : V → W → Prop)
    (As : List (Formula I V)) (x : W) :
    Sat R e (allList As) x ↔ ∀ A, A ∈ As → Sat R e A x := by
  induction As with
  | nil => simp [allList]
  | cons A As ih =>
    change (Sat R e A x ∧ Sat R e (allList As) x) ↔ _
    rw [ih]
    constructor
    · rintro ⟨ha, hs⟩ B hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ha
      · exact hs B hb
    · intro h
      exact ⟨h A (by simp), fun B hb => h B (by simp [hb])⟩
/-- Manuscript §3.2, exactly the original recursive uniform-height tag. -/
def uniformHeight (i : I) : Nat → Formula I V
  | 0 => .box i .bot
  | n+1 => .conj (dia i top) (.box i (uniformHeight i n))

theorem uniformHeight_peak (R : I → W → W → Prop) (e : V → W → Prop)
    (i : I) (n : Nat) (x : W) (h : Sat R e (uniformHeight i n) x) :
    Peak (R i) x n := by
  induction n generalizing x with
  | zero =>
    change ∀ y, R i x y → False at h
    refine ⟨True.intro, ?_⟩
    intro k hk
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      obtain ⟨y,hy,_⟩ := hk
      exact False.elim (h y hy)
  | succ n ih =>
    change Sat R e (dia i top) x ∧
      (∀ y, R i x y → Sat R e (uniformHeight i n) y) at h
    obtain ⟨y,hy,_⟩ := (sat_dia R e i top x).mp h.1
    exact peak_of_all_successors (R i) x n ⟨y,hy⟩
      (fun z hz => ih z (h.2 z hz))

theorem ground_uniformHeight (i : I) (n : Nat) : Ground (uniformHeight (V := V) i n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨True.intro,ih⟩

end Formula

def sort (n : Nat) : F := uniformHeight .s n
def bIndex (r : Bool) : Nat := if r then 1 else 0
def B (r : Bool) : F := sort (bIndex r)
def H : F := sort 2
def AState (j : Nat) : F := sort (j+3)

def T (r : Bool) (X : F) : F :=
  .conj (B r) (.conj (dia .a top) (.box .a (.conj (B r) X)))

def E (r : Bool) : Nat → F
  | 0 => .conj (B r) (.box .a .bot)
  | n+1 => T r (E r n)

def C (r : Bool) (X : F) : F :=
  .conj (dia .c (B r)) (.box .c (.impl (B r) X))

def Q (j : Nat) (X Y : F) : F :=
  dia .g (.conj (AState j) (.conj (C false X) (C true Y)))

def cfgTest {S : Type} (idx : S → Nat) (u : Config S) : F :=
  Q (idx u.state) (E false u.k) (E true u.l)

def pat (r : Bool) (p : Pattern) (X : F) : F :=
  match p with
  | .plain => X
  | .shift => T r X
  | .zero => E r 0

def returnTest : F := .conj (dia .g top) (.box .g H)
def ret : F := .box .g (.box .c (.conj returnTest (.box .a returnTest)))

def dDia (X : F) : F :=
  .disj (dia .g (dia .c (dia .g X)))
    (dia .g (dia .c (dia .a (dia .g X))))

def D {W : Type} (R : Rel W) (x y : W) : Prop :=
  (∃ u v, R .g x u ∧ R .c u v ∧ R .g v y) ∨
    (∃ u v w, R .g x u ∧ R .c u v ∧ R .a v w ∧ R .g w y)

def delta (X : F) : F :=
  .disj (.conj X (dDia (.neg X))) (.conj (.neg X) (dDia X))

section Semantics
variable {W : Type} (R : Rel W) (e : Val W)

theorem sort_disjoint (x : W) (i j : Nat)
    (hi : Sat R e (sort i) x) (hj : Sat R e (sort j) x) : i = j :=
  peak_unique (R .s) x (uniformHeight_peak R e .s i x hi)
    (uniformHeight_peak R e .s j x hj)

theorem B_not_H (r : Bool) (x : W) (hb : Sat R e (B r) x) : ¬ Sat R e H x := by
  intro hh
  have he := sort_disjoint R e x (bIndex r) 2 hb hh
  cases r <;> simp [bIndex] at he

theorem B_unique (r t : Bool) (x : W)
    (hr : Sat R e (B r) x) (ht : Sat R e (B t) x) : r = t := by
  have he := sort_disjoint R e x (bIndex r) (bIndex t) hr ht
  cases r <;> cases t <;> simp_all [bIndex]

theorem sat_T (r : Bool) (X : F) (x : W) :
    Sat R e (T r X) x ↔ Sat R e (B r) x ∧ (∃ y, R .a x y) ∧
      (∀ y, R .a x y → Sat R e (B r) y ∧ Sat R e X y) := by
  simp only [T, Sat, sat_dia, sat_top, and_true]

theorem E_sort (r : Bool) (n : Nat) (x : W) (h : Sat R e (E r n) x) :
    Sat R e (B r) x := by
  cases n with
  | zero => exact h.1
  | succ n => exact ((sat_T R e r (E r n) x).mp h).1

theorem sat_C (r : Bool) (X : F) (x : W) :
    Sat R e (C r X) x ↔ (∃ y, R .c x y ∧ Sat R e (B r) y) ∧
      (∀ y, R .c x y → Sat R e (B r) y → Sat R e X y) := by
  simp only [C, Sat, sat_dia]

theorem sat_Q (j : Nat) (X Y : F) (x : W) :
    Sat R e (Q j X Y) x ↔ ∃ u, R .g x u ∧ Sat R e (AState j) u ∧
      Sat R e (C false X) u ∧ Sat R e (C true Y) u := by
  simp only [Q, sat_dia, Sat]

theorem sat_dDia (X : F) (x : W) :
    Sat R e (dDia X) x ↔ ∃ y, D R x y ∧ Sat R e X y := by
  simp only [dDia, Sat, sat_dia]
  constructor
  · rintro (⟨u, hu, v, hv, y, hy, hx⟩ | ⟨u, hu, v, hv, w, hw, y, hy, hx⟩)
    · exact ⟨y, Or.inl ⟨u,v,hu,hv,hy⟩, hx⟩
    · exact ⟨y, Or.inr ⟨u,v,w,hu,hv,hw,hy⟩, hx⟩
  · rintro ⟨y, hy, hx⟩
    rcases hy with ⟨u,v,hu,hv,hg⟩ | ⟨u,v,w,hu,hv,ha,hg⟩
    · exact Or.inl ⟨u,hu,v,hv,y,hg,hx⟩
    · exact Or.inr ⟨u,hu,v,hv,w,ha,y,hg,hx⟩

theorem sat_delta (X : F) (x : W) :
    Sat R e (delta X) x ↔ Disagrees (D R) (Sat R e X) x := by
  classical
  simp only [delta, Sat, sat_dDia, Disagrees]
  constructor
  · rintro (⟨hx, y, hy, hny⟩ | ⟨hnx, y, hy, hp⟩)
    · exact ⟨y, hy, fun h => hny (h.mp hx)⟩
    · exact ⟨y, hy, fun h => hnx (h.mpr hp)⟩
  · rintro ⟨y, hy, h⟩
    by_cases hx : Sat R e X x
    · left
      exact ⟨hx, y, hy, fun hp => h ⟨fun _ => hp, fun _ => hx⟩⟩
    · right
      refine ⟨hx, y, hy, Classical.byContradiction ?_⟩
      intro hn
      exact h ⟨fun h1 => False.elim (hx h1), fun h1 => False.elim (hn h1)⟩

theorem sat_return (x : W) : Sat R e returnTest x ↔
    (∃ y, R .g x y) ∧ ∀ y, R .g x y → Sat R e H y := by
  simp only [returnTest, Sat, sat_dia, sat_top, and_true]

theorem ret_gc (x u v : W) (h : Sat R e ret x) (hu : R .g x u) (hv : R .c u v) :
    Sat R e returnTest v := (h u hu v hv).1

theorem ret_gca (x u v w : W) (h : Sat R e ret x)
    (hu : R .g x u) (hv : R .c u v) (hw : R .a v w) :
    Sat R e returnTest w := (h u hu v hv).2 w hw

theorem ret_D_H (x y : W) (h : Sat R e ret x) (hd : D R x y) : Sat R e H y := by
  rcases hd with ⟨u,v,hu,hv,hy⟩ | ⟨u,v,w,hu,hv,hw,hy⟩
  · exact ((sat_return R e v).mp (ret_gc R e x u v h hu hv)).2 y hy
  · exact ((sat_return R e w).mp (ret_gca R e x u v w h hu hv hw)).2 y hy
end Semantics

-- Groundness is proved structurally, rather than by a syntactic variable scan.
theorem ground_sort (n : Nat) : Ground (sort n) := ground_uniformHeight Role.s n
theorem ground_B (r : Bool) : Ground (B r) := ground_sort _
theorem ground_H : Ground H := ground_sort _
theorem ground_T (r : Bool) (X : F) (h : Ground X) : Ground (T r X) :=
  ⟨ground_B r, True.intro, ground_B r, h⟩
theorem ground_E (r : Bool) (n : Nat) : Ground (E r n) := by
  induction n with
  | zero => exact ⟨ground_B r, True.intro⟩
  | succ n ih => exact ground_T r _ ih

theorem ground_C (r : Bool) (X : F) (h : Ground X) : Ground (C r X) :=
  ⟨ground_B r, ground_B r, h⟩
theorem ground_Q (j : Nat) (X Y : F) (hx : Ground X) (hy : Ground Y) : Ground (Q j X Y) :=
  ⟨ground_sort _, ground_C false X hx, ground_C true Y hy⟩
theorem ground_cfgTest {S : Type} (idx : S → Nat) (u : Config S) : Ground (cfgTest idx u) :=
  ground_Q _ _ _ (ground_E false u.k) (ground_E true u.l)
theorem ground_dDia (X : F) (h : Ground X) : Ground (dDia X) := ⟨h,h⟩
end KMargins
