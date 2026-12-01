module

public import KCounter.ModalCore

/-! Finite-colour quasi-kernel recursion, on arbitrary directed relations.
    No finiteness of the carrier and no choice of individual vertices. -/
@[expose] public section

namespace KCounter.Selector

universe u
variable {W : Type u}

abbrev Pred (W : Type u) := W → Prop

def Pre (R : W → W → Prop) (A : Pred W) : Pred W :=
  fun x => ∃ y, R x y ∧ A y

def Independent (R : W → W → Prop) (A : Pred W) : Prop :=
  ∀ x y, A x → A y → R x y → False

def Covers (D : Pred W) (cs : List (Pred W)) : Prop :=
  ∀ x, D x → ∃ C, C ∈ cs ∧ C x

def IndependentClasses (R : W → W → Prop) (cs : List (Pred W)) : Prop :=
  ∀ C, C ∈ cs → Independent R C

def Near2 (R : W → W → Prop) (A : Pred W) (x : W) : Prop :=
  A x ∨ Pre R A x ∨ Pre R (Pre R A) x

def inside (D C : Pred W) : Pred W := fun x => D x ∧ C x

def rest (R : W → W → Prop) (D C : Pred W) : Pred W :=
  fun x => D x ∧ ¬ (inside D C x ∨ Pre R (inside D C) x)

-- The exact recurrence (10) of audit v5. It is structural on a finite list.
def qkernel (R : W → W → Prop) : List (Pred W) → Pred W → Pred W
  | [], _ => fun _ => False
  | C :: cs, D =>
    let G' := qkernel R cs (rest R D C)
    fun x => G' x ∨ (inside D C x ∧ ¬ Pre R G' x)

theorem near2_mono (R : W → W → Prop) (A B : Pred W)
    (h : ∀ x, A x → B x) (x : W) (hx : Near2 R A x) : Near2 R B x := by
  rcases hx with ha | hp | hpp
  · exact Or.inl (h x ha)
  · rcases hp with ⟨y, hr, hy⟩
    exact Or.inr (Or.inl ⟨y, hr, h y hy⟩)
  · rcases hpp with ⟨y, hxy, z, hyz, hz⟩
    exact Or.inr (Or.inr ⟨y, hxy, z, hyz, h z hz⟩)

-- The proof does not need the classes to be pairwise disjoint; coverage
-- and independence suffice. Consequently it applies to induced subdomains.
theorem qkernel_spec (R : W → W → Prop) (cs : List (Pred W)) :
    ∀ D : Pred W, Covers D cs → IndependentClasses R cs →
      (∀ x, qkernel R cs D x → D x) ∧
      Independent R (qkernel R cs D) ∧
      (∀ x, D x → Near2 R (qkernel R cs D) x) := by
  classical
  induction cs with
  | nil =>
    intro D hc hi
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact False.elim hx
    · intro x y hx hy hr
      exact hx
    · intro x hx
      rcases hc x hx with ⟨C, hC, _⟩
      simp at hC
  | cons C cs ih =>
    intro D hc hi
    let V := inside D C
    let D' := rest R D C
    let G' := qkernel R cs D'
    let G : Pred W := fun x => G' x ∨ (V x ∧ ¬ Pre R G' x)
    change (∀ x, G x → D x) ∧ Independent R G ∧ (∀ x, D x → Near2 R G x)
    have hC : Independent R C := hi C (by simp)
    have hc' : Covers D' cs := by
      intro x hx
      rcases hc x hx.1 with ⟨K, hm, hk⟩
      rcases List.mem_cons.mp hm with heq | hm'
      · subst K
        exact False.elim (hx.2 (Or.inl ⟨hx.1, hk⟩))
      · exact ⟨K, hm', hk⟩
    have hi' : IndependentClasses R cs := by
      intro K hm
      exact hi K (List.mem_cons.mpr (Or.inr hm))
    obtain ⟨hsub, hind, hnear⟩ := ih D' hc' hi'
    have hmono : ∀ x, G' x → G x := fun x hx => Or.inl hx
    have hvstep : ∀ y, V y → G y ∨ Pre R G y := by
      intro y hy
      by_cases he : Pre R G' y
      · rcases he with ⟨z, hr, hz⟩
        exact Or.inr ⟨z, hr, hmono z hz⟩
      · exact Or.inl (Or.inr ⟨hy, he⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | ⟨hv, _⟩
      · exact (hsub x hx).1
      · exact hv.1
    · intro x y hx hy hr
      rcases hx with hx | ⟨hvx, hnx⟩
      · rcases hy with hy | ⟨hvy, hny⟩
        · exact hind x y hx hy hr
        · exact (hsub x hx).2 (Or.inr ⟨y, hr, hvy⟩)
      · rcases hy with hy | ⟨hvy, hny⟩
        · exact hnx ⟨y, hr, hy⟩
        · exact hC x y hvx.2 hvy.2 hr
    · intro x hx
      by_cases hv : V x
      · rcases hvstep x hv with hg | hp
        · exact Or.inl hg
        · exact Or.inr (Or.inl hp)
      · by_cases hp : Pre R V x
        · rcases hp with ⟨y, hxy, hy⟩
          rcases hvstep y hy with hg | hpg
          · exact Or.inr (Or.inl ⟨y, hxy, hg⟩)
          · exact Or.inr (Or.inr ⟨y, hxy, hpg⟩)
        · have hd' : D' x := ⟨hx, fun h => h.elim hv hp⟩
          exact near2_mono R G' G hmono x (hnear x hd')

-- Abstract agreement transfer. E is the disagreement relation in the
-- application, and H is the bounded path relation on hubs.
def Agrees2 (H : W → W → Prop) (G : Pred W) (x : W) : Prop :=
  (∀ y, H x y → (G x ↔ G y)) ∧
  (∀ y z, H x y → H y z → (G x ↔ G z))

theorem agreement_excludes_edges (E H : W → W → Prop) (D G : Pred W)
    (hEH : ∀ x y, E x y → H x y)
    (hind : Independent E G)
    (hnear : ∀ x, D x → Near2 E G x)
    (x : W) (hx : D x) (ha : Agrees2 H G x) :
    ∀ y, ¬ E x y := by
  classical
  intro y he
  by_cases hg : G x
  · exact hind x y hg ((ha.1 y (hEH x y he)).mp hg) he
  · rcases hnear x hx with hg' | hp | hpp
    · exact hg hg'
    · rcases hp with ⟨z, he', hz⟩
      exact hg ((ha.1 z (hEH x z he')).mpr hz)
    · rcases hpp with ⟨z, hxz, t, hzt, ht⟩
      exact hg ((ha.2 z t (hEH x z hxz) (hEH z t hzt)).mpr ht)

end KCounter.Selector
