module

public import KMargins.ReductionSyntax

/-! Finite first-missing-stage partition and return-context selector. -/
@[expose] public section

set_option autoImplicit false
namespace KMargins
open Formula

def firstFail (A : Nat → F) (i : Nat) : F :=
  .conj (bigAnd (i+1) A) (.neg (A (i+1)))

def stage (N : Nat) (A : Nat → F) (i : Nat) : F :=
  if i < N then firstFail A i else .neg (bigOr N (firstFail A))

def runTests (M : Machine) (i : Nat) : F := cfgTest Fin.val (M.run i)
def selectN (M : Machine) (i : Nat) (r : Bool) : Nat :=
  let u := M.run i
  let b := (M.instr u.state).active u
  if r then b.right.base u.l else b.left.base u.k

def selector (N : Nat) (L : Nat → F) (num : Nat → Bool → Nat) : F :=
  .disj (.conj H (upForm (N+1) L))
    (bigOr N (fun i => .conj (dia .g (L i)) (.disj (E false (num i false)) (E true (num i true)))))

def witness (M : Machine) (N : Nat) (b : Bool) : F :=
  let L := stage N (runTests M)
  if b then secondForm (N+1) L else selector N L (selectN M)

section Partition
variable {W : Type} (R : Rel W) (e : Val W) (N : Nat) (A : Nat → F)

theorem sat_firstFail (i : Nat) (x : W) : Sat R e (firstFail A i) x ↔
    (∀ j, j ≤ i → Sat R e (A j) x) ∧ ¬ Sat R e (A (i+1)) x := by
  change (Sat R e (bigAnd (i+1) A) x ∧ ¬ Sat R e (A (i+1)) x) ↔ _
  rw [sat_bigAnd]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨fun j hj => h j (by omega),hn⟩
  · rintro ⟨h,hn⟩
    exact ⟨fun j hj => h j (by omega),hn⟩

theorem sat_stage_active (i : Nat) (hi : i < N) (x : W) :
    Sat R e (stage N A i) x ↔ (∀ j, j ≤ i → Sat R e (A j) x) ∧
      ¬ Sat R e (A (i+1)) x := by
  rw [stage, ite_eq_left hi, sat_firstFail]

theorem sat_stage_residual (x : W) : Sat R e (stage N A N) x ↔
    ¬ ∃ i, i < N ∧ Sat R e (firstFail A i) x := by
  rw [stage, ite_eq_right (Nat.lt_irrefl N)]
  change (¬ Sat R e (bigOr N (firstFail A)) x) ↔ _
  rw [sat_bigOr]

theorem firstFail_unique (i j : Nat) (x : W)
    (hi : Sat R e (firstFail A i) x) (hj : Sat R e (firstFail A j) x) : i = j := by
  obtain ⟨hai,hni⟩ := (sat_firstFail R e A i x).mp hi
  obtain ⟨haj,hnj⟩ := (sat_firstFail R e A j x).mp hj
  by_cases he : i = j
  · exact he
  · exfalso
    by_cases hlt : i < j
    · exact hni (haj (i+1) (by omega))
    · exact hnj (hai (j+1) (by omega))

theorem stage_exists (x : W) : ∃ i, i < N+1 ∧ Sat R e (stage N A i) x := by
  classical
  by_cases h : ∃ i, i < N ∧ Sat R e (firstFail A i) x
  · obtain ⟨i,hi,hs⟩ := h
    exact ⟨i,by omega,by simpa only [stage,ite_eq_left hi] using hs⟩
  · exact ⟨N,by omega,(sat_stage_residual R e N A x).mpr h⟩

theorem stage_unique (x : W) (i j : Nat) (hi : i < N+1) (hj : j < N+1)
    (hI : Sat R e (stage N A i) x) (hJ : Sat R e (stage N A j) x) : i = j := by
  by_cases h1 : i < N
  · have hFi : Sat R e (firstFail A i) x := by simpa only [stage,ite_eq_left h1] using hI
    by_cases h2 : j < N
    · exact firstFail_unique R e A i j x hFi (by simpa only [stage,ite_eq_left h2] using hJ)
    · have hEq : j = N := by omega
      subst j
      exact False.elim ((sat_stage_residual R e N A x).mp hJ ⟨i,h1,hFi⟩)
  · have he : i = N := by omega
    subst i
    by_cases h2 : j < N
    · exact False.elim ((sat_stage_residual R e N A x).mp hI
        ⟨j,h2,by simpa only [stage,ite_eq_left h2] using hJ⟩)
    · omega

noncomputable def stageColor (x : W) : Nat := Classical.choose (stage_exists R e N A x)

theorem stageColor_bound (x : W) : stageColor R e N A x < N+1 :=
  (Classical.choose_spec (stage_exists R e N A x)).1

theorem stageColor_spec (i : Nat) (x : W) (hi : i < N+1) :
    Sat R e (stage N A i) x ↔ stageColor R e N A x = i := by
  have h := (Classical.choose_spec (stage_exists R e N A x)).2
  constructor
  · intro hs
    exact stage_unique R e N A x _ _ (stageColor_bound R e N A x) hi h hs
  · intro he
    rw [← he]
    exact h
end Partition

/-- A finite prefix either is entirely present or has a first missing step. -/
theorem prefix_or_missing (P : Nat → Prop) (h0 : P 0) (N : Nat) :
    (∀ j, j ≤ N → P j) ∨
      ∃ i, i < N ∧ (∀ j, j ≤ i → P j) ∧ ¬ P (i+1) := by
  classical
  induction N with
  | zero =>
    left
    intro j hj
    have he : j = 0 := by omega
    simpa [he] using h0
  | succ N ih =>
    rcases ih with hAll | ⟨i,hi,hPre,hNo⟩
    · by_cases h : P (N+1)
      · left
        intro j hj
        by_cases hle : j ≤ N
        · exact hAll j hle
        · have he : j = N+1 := by omega
          simpa [he] using h
      · exact Or.inr ⟨N,by omega,hAll,h⟩
    · exact Or.inr ⟨i,by omega,hPre,hNo⟩

theorem first_missing {W : Type} (R : Rel W) (e : Val W) (N : Nat) (A : Nat → F) (x : W)
    (h0 : Sat R e (A 0) x) (hN : ¬ Sat R e (A N) x) :
    ∃ i, i < N ∧ Sat R e (stage N A i) x := by
  rcases prefix_or_missing (fun i => Sat R e (A i) x) h0 N with ha | ⟨i,hi,hp,hn⟩
  · exact False.elim (hN (ha N (by omega)))
  · exact ⟨i,hi,(sat_stage_active R e N A i hi x).mpr ⟨hp,hn⟩⟩

theorem ground_firstFail (A : Nat → F) (hA : ∀ i, Ground (A i)) (i : Nat) :
    Ground (firstFail A i) := ⟨ground_bigAnd _ _ (fun j _ => hA j),hA _⟩

theorem ground_stage (N : Nat) (A : Nat → F) (hA : ∀ i, Ground (A i)) (i : Nat) :
    Ground (stage N A i) := by
  by_cases h : i < N
  · rw [stage, ite_eq_left h]
    exact ground_firstFail A hA i
  · rw [stage, ite_eq_right h]
    exact ground_bigOr _ _ (fun j _ => ground_firstFail A hA j)

theorem ground_selector (N : Nat) (L : Nat → F) (num : Nat → Bool → Nat)
    (hL : ∀ i, Ground (L i)) : Ground (selector N L num) := by
  refine ⟨⟨ground_H,ground_upForm _ _ (fun i _ => hL i)⟩,ground_bigOr _ _ ?_⟩
  intro i _
  exact ⟨hL i,ground_E false _,ground_E true _⟩

theorem ground_witness (M : Machine) (N : Nat) (b : Bool) : Ground (witness M N b) := by
  have hL : ∀ i, Ground (stage N (runTests M) i) :=
    ground_stage N _ (fun i => ground_cfgTest Fin.val (M.run i))
  cases b with
  | false => exact ground_selector _ _ _ hL
  | true => exact ground_secondForm _ _ (fun i _ => hL i)

section Selector
variable {W : Type} (R : Rel W) (e : Val W) (N : Nat) (L : Nat → F)
variable (num : Nat → Bool → Nat)

theorem sat_selector (v : W) : Sat R e (selector N L num) v ↔
    (Sat R e H v ∧ Sat R e (upForm (N+1) L) v) ∨
      ∃ j, j < N ∧ (∃ y, R .g v y ∧ Sat R e (L j) y) ∧
        (Sat R e (E false (num j false)) v ∨ Sat R e (E true (num j true)) v) := by
  simp only [selector, Sat, sat_bigOr, sat_dia]

theorem selector_on_H (v : W) (hH : Sat R e H v) :
    Sat R e (selector N L num) v ↔ Sat R e (upForm (N+1) L) v := by
  rw [sat_selector]
  constructor
  · rintro (⟨_,hu⟩ | ⟨j,_,_,he⟩)
    · exact hu
    · rcases he with he | he
      · exact False.elim (B_not_H R e false v (E_sort R e false _ v he) hH)
      · exact False.elim (B_not_H R e true v (E_sort R e true _ v he) hH)
  · intro h
    exact Or.inl ⟨hH,h⟩

theorem selector_on_number (col : W → Nat)
    (hColor : ∀ j y, j < N+1 → (Sat R e (L j) y ↔ col y = j))
    (v : W) (i : Nat) (hi : i < N)
    (hReturn : ∃ y, R .g v y) (hSame : ∀ y, R .g v y → col y = i) (r : Bool) :
    (Sat R e (B r) v ∧ Sat R e (selector N L num) v) ↔ Sat R e (E r (num i r)) v := by
  constructor
  · rintro ⟨hb,hp⟩
    rcases (sat_selector R e N L num v).mp hp with ⟨hh,_⟩ | ⟨j,hj,⟨y,hy,hL⟩,hE⟩
    · exact False.elim (B_not_H R e r v hb hh)
    · have hji : j = i := ((hColor j y (by omega)).mp hL).symm.trans (hSame y hy)
      subst j
      rcases hE with he | he
      · have hr : r = false := B_unique R e r false v hb (E_sort R e false _ v he)
        subst r
        exact he
      · have hr : r = true := B_unique R e r true v hb (E_sort R e true _ v he)
        subst r
        exact he
  · intro he
    refine ⟨E_sort R e r _ v he,(sat_selector R e N L num v).mpr (Or.inr ?_)⟩
    obtain ⟨y,hy⟩ := hReturn
    refine ⟨i,hi,⟨y,hy,(hColor i y (by omega)).mpr (hSame y hy)⟩,?_⟩
    cases r with
    | false => exact Or.inl he
    | true => exact Or.inr he
end Selector
end KMargins
