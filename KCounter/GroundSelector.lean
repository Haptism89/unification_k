module

public import KCounter.Selector

/-! Syntactic realization of the selector recursion. The predecessor
    operator is a formula transformer, not an extra object-language modality. -/
@[expose] public section

namespace KCounter.GroundSelector

open Formula Selector
universe u
variable {W : Type u}

def diaN : Nat → Formula → Formula
  | 0, a => a
  | n+1, a => dia (diaN n a)

def orList : List Formula → Formula
  | [] => bot
  | a :: as => disj a (orList as)

theorem ground_diaN (n : Nat) (a : Formula) (ha : Ground a) : Ground (diaN n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact ih

theorem ground_orList (as : List Formula) :
    (∀ a, a ∈ as → Ground a) → Ground (orList as) := by
  induction as with
  | nil => intro h; exact True.intro
  | cons a as ih =>
    intro h
    exact ⟨h a (by simp), ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))⟩

theorem sat_diaN (R : W → W → Prop) (v : Nat → W → Prop) (n : Nat) (a : Formula) :
    ∀ x : W, Sat R v x (diaN n a) ↔ ∃ y, Path R n x y ∧ Sat R v y a := by
  induction n with
  | zero =>
    intro x
    constructor
    · intro h
      exact ⟨x, Path.nil x, h⟩
    · intro h
      rcases h with ⟨y, hp, hy⟩
      cases hp with
      | nil => exact hy
  | succ n ih =>
    intro x
    constructor
    · intro h
      rcases h with ⟨y, hxy, hy⟩
      rcases (ih y).mp hy with ⟨z, hp, hz⟩
      exact ⟨z, Path.cons hxy hp, hz⟩
    · intro h
      rcases h with ⟨z, hp, hz⟩
      cases hp with
      | cons hxy hpath =>
        exact ⟨_, hxy, (ih _).mpr ⟨_, hpath, hz⟩⟩

theorem sat_orList (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (as : List Formula) : Sat R v x (orList as) ↔ ∃ a, a ∈ as ∧ Sat R v x a := by
  induction as with
  | nil =>
    constructor
    · intro h
      exact False.elim h
    · intro h
      rcases h with ⟨a, ha, _⟩
      simp at ha
  | cons a as ih =>
    change Sat R v x (disj a (orList as)) ↔ ∃ b, b ∈ a :: as ∧ Sat R v x b
    rw [sat_disj, ih]
    constructor
    · intro h
      rcases h with ha | ⟨b, hb, hs⟩
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, List.mem_cons.mpr (Or.inr hb), hs⟩
    · intro h
      rcases h with ⟨b, hb, hs⟩
      rcases List.mem_cons.mp hb with he | hm
      · subst b
        exact Or.inl hs
      · exact Or.inr ⟨b, hm, hs⟩

-- Endpoint-guarded positive paths of length 1 through 4.
-- Source membership in the hub domain is enforced by the class formula.
def hubDiamond (U a : Formula) : Formula :=
  orList ([1, 2, 3, 4].map (fun n => diaN n (conj U a)))

def HubEdge (R : W → W → Prop) (v : Nat → W → Prop) (U : Formula)
    (x y : W) : Prop :=
  Sat R v y U ∧ ∃ n : Nat, n ∈ [1, 2, 3, 4] ∧ Path R n x y

theorem ground_hubDiamond (U a : Formula) (hU : Ground U) (ha : Ground a) :
    Ground (hubDiamond U a) := by
  apply ground_orList
  intro f hf
  rcases List.mem_map.mp hf with ⟨n, _, rfl⟩
  exact ground_diaN n (conj U a) ⟨hU, ha⟩

theorem sat_hubDiamond (R : W → W → Prop) (v : Nat → W → Prop)
    (U a : Formula) (x : W) :
    Sat R v x (hubDiamond U a) ↔ Pre (HubEdge R v U) (fun y => Sat R v y a) x := by
  unfold hubDiamond
  rw [sat_orList]
  constructor
  · intro h
    rcases h with ⟨f, hf, hs⟩
    rcases List.mem_map.mp hf with ⟨n, hn, rfl⟩
    rcases (sat_diaN R v n (conj U a) x).mp hs with ⟨y, hp, hya⟩
    exact ⟨y, ⟨hya.1, n, hn, hp⟩, hya.2⟩
  · intro h
    rcases h with ⟨y, ⟨hU, n, hn, hp⟩, ha⟩
    refine ⟨diaN n (conj U a), List.mem_map.mpr ⟨n, hn, rfl⟩, ?_⟩
    exact (sat_diaN R v n (conj U a) x).mpr ⟨y, hp, ⟨hU, ha⟩⟩

-- This expands the disagreement diamond in audit v5, §3.3.
def disagreementDiamond (U : Formula) (cs : List Formula) (a : Formula) : Formula :=
  orList (cs.map (fun C => conj C (hubDiamond U (conj (neg C) a))))

def Disagreement (R : W → W → Prop) (v : Nat → W → Prop)
    (U : Formula) (cs : List Formula) (x y : W) : Prop :=
  ∃ C, C ∈ cs ∧ Sat R v x C ∧ HubEdge R v U x y ∧ ¬ Sat R v y C

theorem ground_disagreementDiamond (U : Formula) (cs : List Formula) (a : Formula)
    (hU : Ground U) (hcs : ∀ C, C ∈ cs → Ground C) (ha : Ground a) :
    Ground (disagreementDiamond U cs a) := by
  apply ground_orList
  intro f hf
  rcases List.mem_map.mp hf with ⟨C, hC, rfl⟩
  exact ⟨hcs C hC, ground_hubDiamond U (conj (neg C) a) hU ⟨hcs C hC, ha⟩⟩

theorem sat_disagreementDiamond (R : W → W → Prop) (v : Nat → W → Prop)
    (U : Formula) (cs : List Formula) (a : Formula) (x : W) :
    Sat R v x (disagreementDiamond U cs a) ↔
      Pre (Disagreement R v U cs) (fun y => Sat R v y a) x := by
  unfold disagreementDiamond
  rw [sat_orList]
  constructor
  · intro h
    rcases h with ⟨f, hf, hs⟩
    rcases List.mem_map.mp hf with ⟨C, hC, rfl⟩
    have hs' : Sat R v x C ∧ Sat R v x (hubDiamond U (conj (neg C) a)) := hs
    rcases (sat_hubDiamond R v U (conj (neg C) a) x).mp hs'.2 with ⟨y, he, hy⟩
    exact ⟨y, ⟨C, hC, hs'.1, he, hy.1⟩, hy.2⟩
  · intro h
    rcases h with ⟨y, ⟨C, hC, hx, he, hny⟩, hy⟩
    refine ⟨conj C (hubDiamond U (conj (neg C) a)), List.mem_map.mpr ⟨C, hC, rfl⟩, ?_⟩
    exact ⟨hx, (sat_hubDiamond R v U (conj (neg C) a) x).mpr ⟨y, he, ⟨hny, hy⟩⟩⟩

-- There is no recursive reference to the resulting formula in pre.
-- A concrete transformer such as disagreementDiamond U cs is fixed first.
def qkernelF (pre : Formula → Formula) : List Formula → Formula → Formula
  | [], _ => bot
  | C :: cs, D =>
    let V := conj D C
    let D' := conj D (neg (disj V (pre V)))
    let G' := qkernelF pre cs D'
    disj G' (conj V (neg (pre G')))

theorem qkernelF_ground (pre : Formula → Formula) (cs : List Formula)
    (hp : ∀ a, Ground a → Ground (pre a)) :
    (∀ C, C ∈ cs → Ground C) → ∀ D, Ground D → Ground (qkernelF pre cs D) := by
  induction cs with
  | nil => intro h D hD; exact True.intro
  | cons C cs ih =>
    intro hc D hD
    let V := conj D C
    let D' := conj D (neg (disj V (pre V)))
    let G' := qkernelF pre cs D'
    have hV : Ground V := ⟨hD, hc C (by simp)⟩
    have hD' : Ground D' := ⟨hD, hV, hp V hV⟩
    have hG' : Ground G' := ih (fun C' hC' => hc C' (List.mem_cons.mpr (Or.inr hC'))) D' hD'
    exact ⟨hG', hV, hp G' hG'⟩

-- Compositional interpretation: the same finite formula works in every
-- frame satisfying the explicit uniform interpretation of pre.
theorem qkernelF_sat (R : W → W → Prop) (v : Nat → W → Prop)
    (E : W → W → Prop) (pre : Formula → Formula)
    (hp : ∀ a x, Sat R v x (pre a) ↔ Pre E (fun y => Sat R v y a) x)
    (cs : List Formula) : ∀ D x,
    Sat R v x (qkernelF pre cs D) ↔
      qkernel E (cs.map (fun C y => Sat R v y C)) (fun y => Sat R v y D) x := by
  induction cs with
  | nil => intro D x; rfl
  | cons C cs ih =>
    intro D x
    let V := conj D C
    let D' := conj D (neg (disj V (pre V)))
    let G' := qkernelF pre cs D'
    let DP : Pred W := fun y => Sat R v y D
    let CP : Pred W := fun y => Sat R v y C
    let GP := qkernel E (cs.map (fun C y => Sat R v y C)) (rest E DP CP)
    have hd' : (fun y => Sat R v y D') = rest E DP CP := by
      funext y
      apply propext
      exact and_congr Iff.rfl (not_congr ((sat_disj R v y V (pre V)).trans
        (or_congr Iff.rfl (hp V y))))
    have hg' : (fun y => Sat R v y G') = GP := by
      funext y
      apply propext
      have hy := ih D' y
      rw [hd'] at hy
      exact hy
    have hgx : Sat R v x G' ↔ GP x := by
      have he : Sat R v x G' = GP x := congrFun hg' x
      rw [he]
    have hpx : Sat R v x (pre G') ↔ Pre E GP x := by
      rw [hp G' x, hg']
    change Sat R v x (disj G' (conj V (neg (pre G')))) ↔
      GP x ∨ (inside DP CP x ∧ ¬ Pre E GP x)
    exact (sat_disj R v x G' (conj V (neg (pre G')))).trans
      (or_congr hgx (and_congr Iff.rfl (not_congr hpx)))

-- Actual ground selector term, with all modal abbreviations expanded by defs.
def selector (U : Formula) (cs : List Formula) : Formula :=
  qkernelF (disagreementDiamond U cs) cs U

theorem selector_ground (U : Formula) (cs : List Formula) (hU : Ground U)
    (hcs : ∀ C, C ∈ cs → Ground C) : Ground (selector U cs) :=
  qkernelF_ground (disagreementDiamond U cs) cs
    (fun a ha => ground_disagreementDiamond U cs a hU hcs ha) hcs U hU

theorem selector_sat (R : W → W → Prop) (v : Nat → W → Prop)
    (U : Formula) (cs : List Formula) (x : W) :
    Sat R v x (selector U cs) ↔
      qkernel (Disagreement R v U cs) (cs.map (fun C y => Sat R v y C))
        (fun y => Sat R v y U) x :=
  qkernelF_sat R v (Disagreement R v U cs) (disagreementDiamond U cs)
    (fun a y => sat_disagreementDiamond R v U cs a y) cs U x

-- Semantic partition assumptions are explicit. They will be discharged by
-- the first-failed-instance partition of a finite successful trace.
def IsPartition (R : W → W → Prop) (v : Nat → W → Prop)
    (U : Formula) (cs : List Formula) : Prop :=
  (∀ x, Sat R v x U → ∃ C, C ∈ cs ∧ Sat R v x C) ∧
  (∀ C, C ∈ cs → ∀ x, Sat R v x C → Sat R v x U) ∧
  (∀ C D, C ∈ cs → D ∈ cs → ∀ x, Sat R v x C → Sat R v x D → C = D)

theorem selector_spec (R : W → W → Prop) (v : Nat → W → Prop)
    (U : Formula) (cs : List Formula) (hpart : IsPartition R v U cs) :
    (∀ x, Sat R v x (selector U cs) → Sat R v x U) ∧
    Independent (Disagreement R v U cs) (fun y => Sat R v y (selector U cs)) ∧
    (∀ x, Sat R v x U →
      Near2 (Disagreement R v U cs) (fun y => Sat R v y (selector U cs)) x) := by
  let E := Disagreement R v U cs
  let D : Pred W := fun x => Sat R v x U
  let eval : Formula → Pred W := fun C x => Sat R v x C
  have hc : Covers D (cs.map eval) := by
    intro x hx
    rcases hpart.1 x hx with ⟨C, hC, hCx⟩
    exact ⟨eval C, List.mem_map.mpr ⟨C, hC, rfl⟩, hCx⟩
  have hi : IndependentClasses E (cs.map eval) := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨C, hC, rfl⟩
    intro x y hx hy he
    rcases he with ⟨B, hB, hBx, _, hnBy⟩
    have heq : B = C := hpart.2.2 B C hB hC x hBx hx
    subst B
    exact hnBy hy
  obtain ⟨hs, hi', hn⟩ := qkernel_spec E (cs.map eval) D hc hi
  have hpoint : ∀ x, Sat R v x (selector U cs) ↔ qkernel E (cs.map eval) D x := by
    intro x
    exact selector_sat R v U cs x
  refine ⟨fun x hx => hs x ((hpoint x).mp hx), ?_, ?_⟩
  · intro x y hx hy he
    exact hi' x y ((hpoint x).mp hx) ((hpoint y).mp hy) he
  · intro x hx
    exact near2_mono E _ _ (fun y hy => (hpoint y).mpr hy) x (hn x hx)

-- Given agreement through H and H², no H-successor can leave the class.
-- The passage from B_8 to this semantic agreement is a later path/guard lemma.
theorem selector_class_agreement (R : W → W → Prop) (v : Nat → W → Prop)
    (U : Formula) (cs : List Formula) (hpart : IsPartition R v U cs)
    (x y : W) (hx : Sat R v x U) (C : Formula) (hC : C ∈ cs)
    (hxC : Sat R v x C) (hxy : HubEdge R v U x y)
    (ha : Agrees2 (HubEdge R v U) (fun z => Sat R v z (selector U cs)) x) :
    Sat R v y C := by
  classical
  obtain ⟨_, hi, hn⟩ := selector_spec R v U cs hpart
  have hEH : ∀ a b, Disagreement R v U cs a b → HubEdge R v U a b := by
    intro a b h
    rcases h with ⟨D, _, _, he, _⟩
    exact he
  have hno := agreement_excludes_edges (Disagreement R v U cs) (HubEdge R v U)
    (fun z => Sat R v z U) (fun z => Sat R v z (selector U cs)) hEH hi hn x hx ha y
  by_contra hy
  exact hno ⟨C, hC, hxC, hxy, hy⟩

end KCounter.GroundSelector
