module

public import KDomino.Labels
public import KUnif.Computability

/-! # Semantic Lindenbaum construction in the ground language (V8 §4).
Uses the original KUnif validity and injective formula numbering. All finite
satisfiability tests are on Type-valued ordinary Kripke frames. Completeness is
proved here by a countable extension and truth lemma, rather than assumed.
In particular this is NOT the quotient of a given frame by ground equivalence.
-/

@[expose] public section

namespace KDomino

open KUnif KUnif.Formula

/-- Finite local satisfiability in an ordinary pointed Kripke model. -/
def PointSat (l : List Formula) : Prop :=
  ∃ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (x : W),
    ∀ a ∈ l, Sat R V x a

/-- Finite satisfiability of a set; the list definition avoids an additional
    choice of decidable equality on infinite sets of formulas. -/
def FinitelySat (Γ : Set Formula) : Prop :=
  ∀ l : List Formula, (∀ a ∈ l, a ∈ Γ) → PointSat l

def GroundSet (Γ : Set Formula) : Prop := ∀ a ∈ Γ, Ground a

theorem finitelySat_mono {Γ Δ : Set Formula} (h : FinitelySat Δ) (hle : Γ ⊆ Δ) :
    FinitelySat Γ := fun l hl => h l (fun a ha => hle (hl a ha))

private theorem pointSat_append_mono {l r : List Formula} (h : PointSat (l ++ r)) :
    PointSat l ∧ PointSat r := by
  obtain ⟨W,R,V,x,h⟩ := h
  exact ⟨⟨W,R,V,x,fun a ha => h a (List.mem_append.2 (Or.inl ha))⟩,
    ⟨W,R,V,x,fun a ha => h a (List.mem_append.2 (Or.inr ha))⟩⟩

/-- Inserting a formula is finitely satisfiable iff it can be satisfied together
    with every finite list drawn from the original set. -/
theorem finitelySat_insert_iff (Γ : Set Formula) (a : Formula) :
    FinitelySat (insert a Γ) ↔
      ∀ l : List Formula, (∀ b ∈ l, b ∈ Γ) → PointSat (a :: l) := by
  classical
  constructor
  · intro h l hl
    apply h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hl b hb)
  · intro h l hl
    let r := l.filter (fun b => decide (b ≠ a))
    have hr : ∀ b ∈ r, b ∈ Γ := by
      intro b hb
      have hm := List.mem_filter.1 hb
      have hne : b ≠ a := of_decide_eq_true hm.2
      exact (Set.mem_insert_iff.1 (hl b hm.1)).resolve_left hne
    obtain ⟨W,R,V,x,hx⟩ := h r hr
    refine ⟨W,R,V,x,?_⟩
    intro b hb
    by_cases he : b = a
    · subst b
      exact hx a (by simp)
    · have hbr : b ∈ r := List.mem_filter.2 ⟨hb, by simp [he]⟩
      exact hx b (List.mem_cons.2 (Or.inr hbr))

/-- If a set is finitely satisfiable, one of the two decisions remains so. -/
theorem finitelySat_decide {Γ : Set Formula} (h : FinitelySat Γ) (a : Formula) :
    FinitelySat (insert a Γ) ∨ FinitelySat (insert (neg a) Γ) := by
  classical
  by_cases hp : FinitelySat (insert a Γ)
  · exact Or.inl hp
  · right
    by_contra hn
    rw [finitelySat_insert_iff] at hp hn
    push Not at hp hn
    obtain ⟨l,hl,hpl⟩ := hp
    obtain ⟨r,hr,hpr⟩ := hn
    obtain ⟨W,R,V,x,hx⟩ := h (l ++ r) (by
      intro b hb
      rcases List.mem_append.1 hb with h | h
      · exact hl b h
      · exact hr b h)
    by_cases ha : Sat R V x a
    · apply hpl
      refine ⟨W,R,V,x,?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact hx b (List.mem_append.2 (Or.inl hb))
    · apply hpr
      refine ⟨W,R,V,x,?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact hx b (List.mem_append.2 (Or.inr hb))

/-- Countable enumeration using the original injective coding. It need not
    be computable for the canonical-model argument. -/
noncomputable def enumFormula (i : ℕ) : Formula := by
  classical
  exact if h : ∃ a : Formula, gnum a = i then Classical.choose h else top

theorem enumFormula_code (a : Formula) : enumFormula (gnum a) = a := by
  classical
  unfold enumFormula
  rw [dite_eq_left (show ∃ b : Formula, gnum b = gnum a from ⟨a,rfl⟩)]
  apply gnum_injective
  exact Classical.choose_spec (show ∃ b : Formula, gnum b = gnum a from ⟨a,rfl⟩)

/-- Decide only ground formulas. The non-ground branch leaves Γ unchanged. -/
noncomputable def nextTheory (Γ : Set Formula) (a : Formula) : Set Formula := by
  classical
  exact if Ground a then
    if FinitelySat (insert a Γ) then insert a Γ else insert (neg a) Γ
  else Γ

theorem subset_nextTheory (Γ : Set Formula) (a : Formula) : Γ ⊆ nextTheory Γ a := by
  classical
  unfold nextTheory
  split
  · split <;> exact Set.subset_insert _ _
  · exact fun _ h => h

theorem nextTheory_ground {Γ : Set Formula} {a : Formula} (h : GroundSet Γ) :
    GroundSet (nextTheory Γ a) := by
  classical
  unfold nextTheory
  split
  · rename_i ha
    split
    · intro b hb
      rcases Set.mem_insert_iff.1 hb with rfl | hb
      · exact ha
      · exact h b hb
    · intro b hb
      rcases Set.mem_insert_iff.1 hb with rfl | hb
      · exact ground_neg.2 ha
      · exact h b hb
  · exact h

theorem nextTheory_finitelySat {Γ : Set Formula} {a : Formula} (h : FinitelySat Γ) :
    FinitelySat (nextTheory Γ a) := by
  classical
  unfold nextTheory
  split
  · split
    · assumption
    · rename_i hnot
      exact (finitelySat_decide h a).resolve_left hnot
  · exact h

theorem nextTheory_decides (Γ : Set Formula) (a : Formula) (ha : Ground a) :
    a ∈ nextTheory Γ a ∨ neg a ∈ nextTheory Γ a := by
  classical
  unfold nextTheory
  rw [ite_eq_left ha]
  split
  · exact Or.inl (Set.mem_insert _ _)
  · exact Or.inr (Set.mem_insert _ _)

noncomputable def theoryStage (Γ : Set Formula) : ℕ → Set Formula
  | 0 => Γ
  | i + 1 => nextTheory (theoryStage Γ i) (enumFormula i)

theorem theoryStage_step (Γ : Set Formula) (i : ℕ) : theoryStage Γ i ⊆ theoryStage Γ (i+1) :=
  subset_nextTheory _ _

theorem theoryStage_mono (Γ : Set Formula) {i j : ℕ} (h : i ≤ j) :
    theoryStage Γ i ⊆ theoryStage Γ j := by
  induction j with
  | zero =>
      have he : i = 0 := by omega
      subst i
      exact fun _ ha => ha
  | succ j ih =>
      by_cases hij : i ≤ j
      · exact fun _ ha => theoryStage_step Γ j (ih hij ha)
      · have he : i = j+1 := by omega
        subst i
        exact fun _ ha => ha

theorem theoryStage_ground {Γ : Set Formula} (h : GroundSet Γ) :
    ∀ i, GroundSet (theoryStage Γ i)
  | 0 => h
  | i+1 => nextTheory_ground (theoryStage_ground h i)

theorem theoryStage_finitelySat {Γ : Set Formula} (h : FinitelySat Γ) :
    ∀ i, FinitelySat (theoryStage Γ i)
  | 0 => h
  | i+1 => nextTheory_finitelySat (theoryStage_finitelySat h i)

noncomputable def completeTheory (Γ : Set Formula) : Set Formula := {a | ∃ i, a ∈ theoryStage Γ i}

/-- Every finite list in the union is already contained in a single stage. -/
theorem list_in_stage (Γ : Set Formula) (l : List Formula)
    (hl : ∀ a ∈ l, a ∈ completeTheory Γ) :
    ∃ i, ∀ a ∈ l, a ∈ theoryStage Γ i := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨i,hi⟩ := hl a (by simp)
      obtain ⟨j,hj⟩ := ih (fun b hb => hl b (List.mem_cons.2 (Or.inr hb)))
      refine ⟨max i j, ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact theoryStage_mono Γ (le_max_left _ _) hi
      · exact theoryStage_mono Γ (le_max_right _ _) (hj b hb)

structure CompleteGroundTheory (Γ : Set Formula) : Prop where
  ground : GroundSet Γ
  finSat : FinitelySat Γ
  decides : ∀ a, Ground a → a ∈ Γ ∨ neg a ∈ Γ

abbrev CanWorld := {Γ : Set Formula // CompleteGroundTheory Γ}

theorem completeTheory_spec {Γ : Set Formula} (hg : GroundSet Γ) (hs : FinitelySat Γ) :
    CompleteGroundTheory (completeTheory Γ) := by
  constructor
  · rintro a ⟨i,hi⟩
    exact theoryStage_ground hg i a hi
  · intro l hl
    obtain ⟨i,hi⟩ := list_in_stage Γ l hl
    exact theoryStage_finitelySat hs i l hi
  · intro a ha
    have hh := nextTheory_decides (theoryStage Γ (gnum a)) (enumFormula (gnum a))
      (by rw [enumFormula_code]; exact ha)
    rw [enumFormula_code] at hh
    rcases hh with h | h
    · exact Or.inl ⟨gnum a + 1, by simpa only [theoryStage, enumFormula_code] using h⟩
    · exact Or.inr ⟨gnum a + 1, by simpa only [theoryStage, enumFormula_code] using h⟩

theorem can_extend {Γ : Set Formula} (hg : GroundSet Γ) (hs : FinitelySat Γ) :
    ∃ x : CanWorld, Γ ⊆ x.val :=
  ⟨⟨completeTheory Γ, completeTheory_spec hg hs⟩, fun _ h => ⟨0,h⟩⟩

/-- Consequence of a finite list, with the original semantic quantifiers. -/
def Entails (l : List Formula) (a : Formula) : Prop :=
  ∀ (W : Type) (R : W → W → Prop) (V : ℕ → Set W) (x : W),
    (∀ b ∈ l, Sat R V x b) → Sat R V x a

namespace CanWorld

theorem not_both (x : CanWorld) (a : Formula) (ha : a ∈ x.val) (hn : neg a ∈ x.val) : False := by
  obtain ⟨W,R,V,w,hw⟩ := x.property.finSat [a,neg a] (by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> assumption)
  exact (hw (neg a) (by simp)) (hw a (by simp))

theorem mem_neg (x : CanWorld) {a : Formula} (ha : Ground a) :
    neg a ∈ x.val ↔ a ∉ x.val := by
  constructor
  · exact fun hn hp => x.not_both a hp hn
  · intro hn
    exact (x.property.decides a ha).resolve_left hn

/-- Complete finitely satisfiable sets are closed under finite semantic
    consequences. This is the only closure principle used below. -/
theorem mem_entails (x : CanWorld) {l : List Formula} {a : Formula}
    (ha : Ground a) (hl : ∀ b ∈ l, b ∈ x.val) (he : Entails l a) : a ∈ x.val := by
  classical
  by_contra hn
  have hna := (x.mem_neg ha).2 hn
  obtain ⟨W,R,V,w,hw⟩ := x.property.finSat (neg a :: l) (by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hna
    · exact hl b hb)
  exact (hw (neg a) (by simp)) (he W R V w (fun b hb => hw b (List.mem_cons.2 (Or.inr hb))))

theorem mem_top (x : CanWorld) : top ∈ x.val :=
  x.mem_entails ground_top (l := []) (by simp) (fun _ _ _ _ _ => trivial)

theorem not_mem_bot (x : CanWorld) : bot ∉ x.val := by
  intro h
  obtain ⟨W,R,V,w,hw⟩ := x.property.finSat [bot] (by simpa using h)
  exact hw bot (by simp)

theorem mem_and (x : CanWorld) {a b : Formula} (ha : Ground a) (hb : Ground b) :
    and a b ∈ x.val ↔ a ∈ x.val ∧ b ∈ x.val := by
  constructor
  · intro hab
    constructor
    · exact x.mem_entails ha (l := [and a b]) (by simpa using hab)
        (fun W R V w hw => (hw (and a b) (by simp)).1)
    · exact x.mem_entails hb (l := [and a b]) (by simpa using hab)
        (fun W R V w hw => (hw (and a b) (by simp)).2)
  · rintro ⟨h₁,h₂⟩
    exact x.mem_entails (ground_and.2 ⟨ha,hb⟩) (l := [a,b]) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption)
      (fun W R V w hw => ⟨hw a (by simp),hw b (by simp)⟩)

theorem mem_or (x : CanWorld) {a b : Formula} (ha : Ground a) (hb : Ground b) :
    or a b ∈ x.val ↔ a ∈ x.val ∨ b ∈ x.val := by
  classical
  constructor
  · intro hor
    by_contra hn
    push Not at hn
    have hna := (x.mem_neg ha).2 hn.1
    have hnb := (x.mem_neg hb).2 hn.2
    obtain ⟨W,R,V,w,hw⟩ := x.property.finSat [or a b, neg a, neg b] (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> assumption)
    rcases hw (or a b) (by simp) with h | h
    · exact (hw (neg a) (by simp)) h
    · exact (hw (neg b) (by simp)) h
  · rintro (h | h)
    · exact x.mem_entails (ground_or.2 ⟨ha,hb⟩) (l := [a]) (by simpa using h)
        (fun W R V w hw => Or.inl (hw a (by simp)))
    · exact x.mem_entails (ground_or.2 ⟨ha,hb⟩) (l := [b]) (by simpa using h)
        (fun W R V w hw => Or.inr (hw b (by simp)))

theorem mem_imp (x : CanWorld) {a b : Formula} (ha : Ground a) (hb : Ground b) :
    imp a b ∈ x.val ↔ (a ∈ x.val → b ∈ x.val) := by
  classical
  constructor
  · intro hab h₁
    exact x.mem_entails hb (l := [imp a b,a]) (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption)
      (fun W R V w hw => hw (imp a b) (by simp) (hw a (by simp)))
  · intro h
    by_cases h₁ : a ∈ x.val
    · exact x.mem_entails (ground_imp.2 ⟨ha,hb⟩) (l := [b]) (by simpa using h h₁)
        (fun W R V w hw _ => hw b (by simp))
    · have hn := (x.mem_neg ha).2 h₁
      exact x.mem_entails (ground_imp.2 ⟨ha,hb⟩) (l := [neg a]) (by simpa using hn)
        (fun W R V w hw hw' => False.elim (hw (neg a) (by simp) hw'))

end CanWorld

/-- Box constraints, restricted to ground formulas by the theory itself. -/
def canBoxes (x : CanWorld) : Set Formula := {a | box a ∈ x.val}

def canRel (x y : CanWorld) : Prop := canBoxes x ⊆ y.val

def canVal : ℕ → Set CanWorld := fun _ => ∅

theorem canBoxes_ground (x : CanWorld) : GroundSet (canBoxes x) :=
  fun a h => ground_box.1 (x.property.ground (box a) h)

/-- If □a is absent, its failure is witnessed at a canonical successor.
    Finite satisfiability of the successor constraints is proved in arbitrary
    pointed models; no truth lemma or modal compactness is used circularly. -/
theorem box_witness (x : CanWorld) {a : Formula} (ha : Ground a) (h : box a ∉ x.val) :
    ∃ y : CanWorld, canRel x y ∧ a ∉ y.val := by
  classical
  have hn := (x.mem_neg (ground_box.2 ha)).2 h
  have hs : FinitelySat (insert (neg a) (canBoxes x)) := by
    rw [finitelySat_insert_iff]
    intro l hl
    obtain ⟨W,R,V,w,hw⟩ := x.property.finSat (neg (box a) :: l.map box) (by
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hn
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.1 hb
        exact hl c hc)
    have hex : ∃ y, R w y ∧ ¬ Sat R V y a := by
      by_contra hn
      apply hw (neg (box a)) (by simp)
      intro y hwy
      by_contra hya
      exact hn ⟨y,hwy,hya⟩
    obtain ⟨y,hwy,hya⟩ := hex
    refine ⟨W,R,V,y,?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hya
    · exact hw (box b) (List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨b,hb,rfl⟩))) y hwy
  have hg : GroundSet (insert (neg a) (canBoxes x)) := by
    intro b hb
    rcases Set.mem_insert_iff.1 hb with rfl | hb
    · exact ground_neg.2 ha
    · exact canBoxes_ground x b hb
  obtain ⟨y,hy⟩ := can_extend hg hs
  refine ⟨y, fun b hb => hy (Set.mem_insert_of_mem _ hb), (y.mem_neg ha).1 ?_⟩
  exact hy (Set.mem_insert _ _)

/-- Ground truth lemma for the new canonical model. -/
theorem can_truth (a : Formula) (ha : Ground a) (x : CanWorld) :
    Sat canRel canVal x a ↔ a ∈ x.val := by
  induction a generalizing x with
  | var i => exact False.elim (not_ground_var i ha)
  | top => exact ⟨fun _ => x.mem_top, fun _ => trivial⟩
  | bot => exact ⟨False.elim, fun h => x.not_mem_bot h⟩
  | and a b ia ib =>
      obtain ⟨ha,hb⟩ := ground_and.1 ha
      rw [sat_and, x.mem_and ha hb, ia ha x, ib hb x]
  | or a b ia ib =>
      obtain ⟨ha,hb⟩ := ground_or.1 ha
      rw [sat_or, x.mem_or ha hb, ia ha x, ib hb x]
  | imp a b ia ib =>
      obtain ⟨ha,hb⟩ := ground_imp.1 ha
      rw [sat_imp, x.mem_imp ha hb, ia ha x, ib hb x]
  | box a ih =>
      have ha' := ground_box.1 ha
      rw [sat_box]
      constructor
      · intro h
        by_contra hn
        obtain ⟨y,hxy,hya⟩ := box_witness x ha' hn
        exact hya ((ih ha' y).1 (h y hxy))
      · intro h y hxy
        exact (ih ha' y).2 (hxy (show a ∈ canBoxes x from h))

/-- The guarded accessibility identity, with *all ground tests* and no
    assumptions about definability of arbitrary subsets. -/
theorem can_edge_of_tests (T : Formula) (hT : Ground T) (x y : CanWorld)
    (h : ∀ a, Ground a → Sat canRel canVal x (gbox T a) → Sat canRel canVal y a) :
    targetRel canRel canVal T x y := by
  constructor
  · intro a ha
    have hg := canBoxes_ground x a ha
    apply (can_truth a hg y).1
    apply h a hg
    apply (sat_gbox_rel T a x).2
    intro z hz
    exact (can_truth a hg z).2 (hz.1 ha)
  · apply h T hT
    exact (sat_gbox_rel T T x).2 (fun z hz => hz.2)

/-- The set of formulas forced at all guarded successors of x. -/
def guardedTests (T : Formula) (x : CanWorld) : Set Formula :=
  {a | Ground a ∧ Sat canRel canVal x (gbox T a)}

/-- Common successor existence: the combined constraints are finitely
    satisfiable by the cut argument. The resulting world need not already
    exist in an arbitrary frame. -/
theorem can_common_of_tests (T : Formula) (hT : Ground T) (y z : CanWorld)
    (h : ∀ a, Ground a → Sat canRel canVal y (gbox T a) →
      ¬ Sat canRel canVal z (gbox T (neg a))) :
    ∃ w, targetRel canRel canVal T y w ∧ targetRel canRel canVal T z w := by
  classical
  let Γ := guardedTests T y ∪ guardedTests T z
  have hg : GroundSet Γ := by
    intro a ha
    rcases ha with ha | ha <;> exact ha.1
  have hs : FinitelySat Γ := by
    intro l hl
    let lY := l.filter (fun a => decide (a ∈ guardedTests T y))
    let θ := bigAnd lY
    have hy : ∀ a ∈ lY, a ∈ guardedTests T y := by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.1 ha).2
    have hθ : Ground θ := ground_bigAnd.2 (fun a ha => (hy a ha).1)
    have hby : Sat canRel canVal y (gbox T θ) := by
      apply (sat_gbox_rel T θ y).2
      intro v hv
      exact (sat_bigAnd v lY).2 (fun a ha => (sat_gbox_rel T a y).1 (hy a ha).2 v hv)
    have hex : ∃ w, targetRel canRel canVal T z w ∧ Sat canRel canVal w θ := by
      by_contra hn
      apply h θ hθ hby
      apply (sat_gbox_rel T (neg θ) z).2
      intro w hw hθw
      exact hn ⟨w,hw,hθw⟩
    obtain ⟨w,hzw,hθw⟩ := hex
    refine ⟨CanWorld,canRel,canVal,w,?_⟩
    intro a ha
    by_cases hya : a ∈ guardedTests T y
    · have hm : a ∈ lY := List.mem_filter.2 ⟨ha,by simp [hya]⟩
      exact (sat_bigAnd w lY).1 hθw a hm
    · have hza := (show a ∈ guardedTests T y ∨ a ∈ guardedTests T z from hl a ha).resolve_left hya
      exact (sat_gbox_rel T a z).1 hza.2 w hzw
  obtain ⟨w,hw⟩ := can_extend hg hs
  refine ⟨w,can_edge_of_tests T hT y w ?_,can_edge_of_tests T hT z w ?_⟩
  · intro a ha hya
    exact (can_truth a ha w).2 (hw (Or.inl ⟨ha,hya⟩))
  · intro a ha hza
    exact (can_truth a ha w).2 (hw (Or.inr ⟨ha,hza⟩))

theorem can_saturation (T : Formula) (hT : Ground T) : GroundSaturation canRel canVal T :=
  ⟨can_edge_of_tests T hT,can_common_of_tests T hT⟩

end KDomino
