module

public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Presentations of monoids (Definition 2.3, Fact 2.4)

A presentation `⟨Σ | P⟩` is given by an alphabet `α` (the type of letters) and a finite list `P`
of defining relations `r = s`, pairs `(r, s)` of words; words are lists of letters, the free
monoid on `α`.

* `Step P x y`: a step from `x = a r b` to `y = a s b` with `(r, s) ∈ P`;
* `WordEq P u v`: `u` can be transformed into `v` by finitely many steps, in either direction;
* **Fact 2.4** (`wordEq_iff_conGen`): `WordEq P` is the least congruence on the free monoid that
  contains `P` (Mathlib's `conGen`), the relation `≈_P` of Definition 2.3;
* renaming the letters along an injective map (`wordEq_map_iff`);
* the right action of letters on the classes of words (`mAct`), used in the countermodel.
-/

@[expose] public section

namespace KUnif

open Relation

variable {α : Type*}

/-- A step: `x = a r b` and `y = a s b` for some defining relation `(r, s) ∈ P` and words
`a, b`. -/
def Step (P : List (List α × List α)) (x y : List α) : Prop :=
  ∃ a b : List α, ∃ e ∈ P, x = a ++ e.1 ++ b ∧ y = a ++ e.2 ++ b

/-- `u ≈_P v`: `u` can be transformed into `v` by finitely many steps, each in either direction.
By Fact 2.4 (`wordEq_iff_conGen`) this is the least congruence on the free monoid containing
`P`. -/
def WordEq (P : List (List α × List α)) : List α → List α → Prop :=
  ReflTransGen fun x y => Step P x y ∨ Step P y x

theorem wordEq_symm {P : List (List α × List α)} {x y : List α} (h : WordEq P x y) :
    WordEq P y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head hbc.symm ih

theorem wordEq_trans {P : List (List α × List α)} {x y z : List α} (h₁ : WordEq P x y)
    (h₂ : WordEq P y z) : WordEq P x z :=
  ReflTransGen.trans h₁ h₂

theorem wordEq_of_mem {P : List (List α × List α)} {e : List α × List α} (he : e ∈ P) :
    WordEq P e.1 e.2 :=
  ReflTransGen.single (Or.inl ⟨[], [], e, he, by simp, by simp⟩)

/-- `≈_P` is compatible with appending a word on the right. -/
theorem wordEq_append_right {P : List (List α × List α)} {x y : List α} (r : List α)
    (h : WordEq P x y) : WordEq P (x ++ r) (y ++ r) := by
  have hs : ∀ a b, Step P a b → Step P (a ++ r) (b ++ r) := by
    rintro a b ⟨α, β, e, he, rfl, rfl⟩
    exact ⟨α, β ++ r, e, he, by simp, by simp⟩
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
      exact ih.tail (hbc.elim (fun h => Or.inl (hs _ _ h)) (fun h => Or.inr (hs _ _ h)))

/-- `≈_P` is compatible with prepending a word on the left. -/
theorem wordEq_append_left {P : List (List α × List α)} {x y : List α} (l : List α)
    (h : WordEq P x y) : WordEq P (l ++ x) (l ++ y) := by
  have hs : ∀ a b, Step P a b → Step P (l ++ a) (l ++ b) := by
    rintro a b ⟨α, β, e, he, rfl, rfl⟩
    exact ⟨l ++ α, β, e, he, by simp, by simp⟩
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
      exact ih.tail (hbc.elim (fun h => Or.inl (hs _ _ h)) (fun h => Or.inr (hs _ _ h)))

/-! ### Fact 2.4: `≈_P` is the least congruence containing `P` -/

/-- The defining relations of `P` as a relation on the free monoid. -/
def presRel (P : List (List α × List α)) (x y : FreeMonoid α) : Prop :=
  (x.toList, y.toList) ∈ P

/-- `WordEq P` as a congruence on the free monoid. -/
def wordCon (P : List (List α × List α)) : Con (FreeMonoid α) where
  r x y := WordEq P x.toList y.toList
  iseqv := ⟨fun _ => ReflTransGen.refl, wordEq_symm, wordEq_trans⟩
  mul' {w x y z} h₁ h₂ := by
    change WordEq P (w.toList ++ y.toList) (x.toList ++ z.toList)
    exact wordEq_trans (wordEq_append_right _ h₁) (wordEq_append_left _ h₂)

/-- **Fact 2.4.** `u ≈_P v` (finitely many steps) iff `u` and `v` are related by the least
congruence on the free monoid that contains the defining relations. -/
theorem wordEq_iff_conGen (P : List (List α × List α)) (u v : List α) :
    WordEq P u v ↔ conGen (presRel P) (FreeMonoid.ofList u) (FreeMonoid.ofList v) := by
  constructor
  · intro h
    induction h with
    | refl => exact (conGen (presRel P)).refl _
    | tail _ hbc ih =>
        refine (conGen (presRel P)).trans ih ?_
        have hstep : ∀ x y, Step P x y →
            conGen (presRel P) (FreeMonoid.ofList x) (FreeMonoid.ofList y) := by
          rintro x y ⟨a, b, e, he, rfl, rfl⟩
          simp only [FreeMonoid.ofList_append]
          exact (conGen (presRel P)).mul ((conGen (presRel P)).mul ((conGen (presRel P)).refl _)
            (ConGen.Rel.of _ _ (by simpa [presRel] using he))) ((conGen (presRel P)).refl _)
        rcases hbc with h | h
        · exact hstep _ _ h
        · exact (conGen (presRel P)).symm (hstep _ _ h)
  · intro h
    have hle : conGen (presRel P) ≤ wordCon P := by
      rw [Con.conGen_le]
      intro x y hxy
      exact wordEq_of_mem (e := (x.toList, y.toList)) hxy
    exact hle h

/-! ### Renaming the letters -/

/-- The relations with every letter renamed by `f`. -/
def mapRules {β : Type*} (f : α → β) (R : List (List α × List α)) : List (List β × List β) :=
  R.map fun e => (e.1.map f, e.2.map f)

theorem step_swap {R : List (List α × List α)} {x y : List α} (h : Step R x y) :
    Step (R.map Prod.swap) y x := by
  obtain ⟨a, b, e, he, rfl, rfl⟩ := h
  exact ⟨a, b, e.swap, List.mem_map.2 ⟨e, he, rfl⟩, rfl, rfl⟩

theorem step_map {β : Type*} {f : α → β} {R : List (List α × List α)} {x y : List α}
    (h : Step R x y) : Step (mapRules f R) (x.map f) (y.map f) := by
  obtain ⟨a, b, e, he, rfl, rfl⟩ := h
  exact ⟨a.map f, b.map f, (e.1.map f, e.2.map f), List.mem_map.2 ⟨e, he, rfl⟩,
    by simp, by simp⟩

theorem step_lift {β : Type*} {f : α → β} (hf : Function.Injective f)
    {R : List (List α × List α)} {X : List α} {y : List β}
    (h : Step (mapRules f R) (X.map f) y) : ∃ Y, y = Y.map f ∧ Step R X Y := by
  obtain ⟨a, b, e', he', hx, rfl⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  obtain ⟨A₁, B, rfl, h1, rfl⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨A, G, rfl, rfl, h2⟩ := List.map_eq_append_iff.1 h1
  have hG : G = e.1 := (List.map_injective_iff.2 hf) h2
  subst hG
  exact ⟨A ++ e.2 ++ B, by simp, A, B, e, he, rfl, rfl⟩

theorem step_lift_back {β : Type*} {f : α → β} (hf : Function.Injective f)
    {R : List (List α × List α)} {X : List α} {y : List β}
    (h : Step (mapRules f R) y (X.map f)) : ∃ Y, y = Y.map f ∧ Step R Y X := by
  obtain ⟨a, b, e', he', rfl, hx⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  obtain ⟨A₁, B, rfl, h1, rfl⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨A, G, rfl, rfl, h2⟩ := List.map_eq_append_iff.1 h1
  have hG : G = e.2 := (List.map_injective_iff.2 hf) h2
  subst hG
  exact ⟨A ++ e.1 ++ B, by simp, A, B, e, he, rfl, rfl⟩

/-- Renaming the letters along an injective map preserves and reflects `≈_P`. -/
theorem wordEq_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    {R : List (List α × List α)} {X Y : List α} :
    WordEq (mapRules f R) (X.map f) (Y.map f) ↔ WordEq R X Y := by
  constructor
  · intro h
    have key : ∀ y, WordEq (mapRules f R) (X.map f) y → ∃ Y', y = Y'.map f ∧ WordEq R X Y' := by
      intro y hy
      induction hy with
      | refl => exact ⟨X, rfl, ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨Y', rfl, hXY⟩ := ih
        rcases hbc with hbc | hbc
        · obtain ⟨Z, rfl, hZ⟩ := step_lift hf hbc
          exact ⟨Z, rfl, hXY.tail (Or.inl hZ)⟩
        · obtain ⟨Z, rfl, hZ⟩ := step_lift_back hf hbc
          exact ⟨Z, rfl, hXY.tail (Or.inr hZ)⟩
    obtain ⟨Y', hY, hXY⟩ := key _ h
    rwa [(List.map_injective_iff.2 hf) hY]
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hxy ih =>
      rcases hxy with hxy | hxy
      · exact ih.tail (Or.inl (step_map hxy))
      · exact ih.tail (Or.inr (step_map hxy))

/-! ### The presented monoid acting on itself by letters -/

/-- `≈_P` as a setoid on words. -/
def wordSetoid (P : List (List α × List α)) : Setoid (List α) where
  r := WordEq P
  iseqv := ⟨fun _ => ReflTransGen.refl, wordEq_symm, wordEq_trans⟩

/-- Right multiplication of a class by a letter: `w̄ ↦ w̄ ā`. -/
def mAct (P : List (List α × List α)) (w : Quotient (wordSetoid P)) (a : α) :
    Quotient (wordSetoid P) :=
  Quotient.lift (s := wordSetoid P) (fun x => Quotient.mk (wordSetoid P) (x ++ [a]))
    (fun _ _ h => Quotient.sound (wordEq_append_right (P := P) [a] h)) w

theorem foldl_mAct (P : List (List α × List α)) :
    ∀ (r x : List α),
      r.foldl (mAct P) (Quotient.mk (wordSetoid P) x) = Quotient.mk (wordSetoid P) (x ++ r)
  | [], x => by simp
  | a :: r, x => by
      rw [List.foldl_cons]
      change r.foldl (mAct P) (Quotient.mk (wordSetoid P) (x ++ [a])) = _
      rw [foldl_mAct P r]
      simp

end KUnif
