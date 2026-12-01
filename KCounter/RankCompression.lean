module

public import KCounter.Countermodel

/-! Independent two-bit, radius-four compression. This proof uses finite
    ordered partitions, not the quasi-kernel theorem. -/
@[expose] public section

namespace KCounter.RankCompression
open Formula Machine Codes Simulation GroundSelector ReductionInput Occurrence Compression Countermodel
universe u
variable {W : Type u}

-- Separation is by positions, even if some classes are empty.
def Separated (R : W → W → Prop) (v : Nat → W → Prop) : List Formula → Prop
  | [] => True
  | C :: cs => (∀ D, D ∈ cs → ∀ x, Sat R v x C → ¬ Sat R v x D) ∧ Separated R v cs

theorem separated_append (R : W → W → Prop) (v : Nat → W → Prop)
    (cs ds : List Formula) (hc : Separated R v cs) (hd : Separated R v ds)
    (hcross : ∀ C, C ∈ cs → ∀ D, D ∈ ds → ∀ x, Sat R v x C → ¬ Sat R v x D) :
    Separated R v (cs ++ ds) := by
  induction cs with
  | nil => exact hd
  | cons C cs ih =>
    change (∀ D, D ∈ cs ++ ds → ∀ x, Sat R v x C → ¬ Sat R v x D) ∧ Separated R v (cs ++ ds)
    refine ⟨?_, ih hc.2 (fun F hF => hcross F (List.mem_cons.mpr (Or.inr hF)))⟩
    intro D hD x hx
    rcases List.mem_append.mp hD with hD | hD
    · exact hc.1 D hD x hx
    · exact hcross C (by simp) D hD x hx

theorem separated_reverse (R : W → W → Prop) (v : Nat → W → Prop)
    (cs : List Formula) (hc : Separated R v cs) : Separated R v cs.reverse := by
  induction cs with
  | nil => exact True.intro
  | cons C cs ih =>
    rw [List.reverse_cons]
    apply separated_append R v cs.reverse [C] (ih hc.2)
    · exact ⟨by intro D hD; simp at hD, True.intro⟩
    · intro D hD F hF x hDx hFx
      have hd : D ∈ cs := by simpa using hD
      have hf : F = C := by simpa using hF
      subst F
      exact hc.1 D hd x hFx hDx

theorem entries_separated (R : W → W → Prop) (v : Nat → W → Prop)
    (M : Nat) (P : Program) (fs : List Formula) : ∀ D,
    Separated R v (classes (entries M P fs D)) := by
  induction fs with
  | nil =>
    intro D
    exact ⟨by intro F hF; simp at hF, True.intro⟩
  | cons f fs ih =>
    intro D
    change (∀ F, F ∈ classes (entries M P fs (conj D (program M P f))) →
      ∀ x, Sat R v x (conj D (neg (program M P f))) → ¬ Sat R v x F) ∧
      Separated R v (classes (entries M P fs (conj D (program M P f))))
    refine ⟨?_, ih _⟩
    intro F hF x hx hFx
    rcases List.mem_map.mp hF with ⟨e,he,rfl⟩
    exact hx.2 (entries_domain R v x M P fs _ e he hFx).2

-- Earlier is strict list-position precedence, not an order on formulas.
inductive Earlier (C D : Formula) : List Formula → Prop where
  | head {cs : List Formula} : D ∈ cs → Earlier C D (C :: cs)
  | tail {F : Formula} {cs : List Formula} : Earlier C D cs → Earlier C D (F :: cs)

theorem earlier_mem {C D : Formula} {cs : List Formula} (h : Earlier C D cs) :
    C ∈ cs ∧ D ∈ cs := by
  induction h with
  | head h => exact ⟨by simp, List.mem_cons.mpr (Or.inr h)⟩
  | tail _ ih => exact ⟨List.mem_cons.mpr (Or.inr ih.1), List.mem_cons.mpr (Or.inr ih.2)⟩

theorem earlier_append {C D : Formula} {cs : List Formula} (h : Earlier C D cs) (ds : List Formula) :
    Earlier C D (cs ++ ds) := by
  induction h with
  | head h => exact Earlier.head (List.mem_append.mpr (Or.inl h))
  | tail _ ih => exact Earlier.tail ih

theorem earlier_last (C D : Formula) (cs : List Formula) (h : C ∈ cs) :
    Earlier C D (cs ++ [D]) := by
  induction cs with
  | nil => simp at h
  | cons F cs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Earlier.head (List.mem_append.mpr (Or.inr (by simp)))
    · exact Earlier.tail (ih h)

theorem earlier_reverse {C D : Formula} {cs : List Formula} (h : Earlier C D cs) :
    Earlier D C cs.reverse := by
  induction h with
  | @head cs h =>
    rw [List.reverse_cons]
    exact earlier_last D C cs.reverse (by simpa using h)
  | @tail F cs _ ih =>
    rw [List.reverse_cons]
    exact earlier_append ih [F]

theorem earlier_total (C D : Formula) (cs : List Formula) (hne : C ≠ D)
    (hC : C ∈ cs) (hD : D ∈ cs) : Earlier C D cs ∨ Earlier D C cs := by
  induction cs with
  | nil => simp at hC
  | cons F cs ih =>
    rcases List.mem_cons.mp hC with hCF | hC'
    · subst F
      rcases List.mem_cons.mp hD with hDC | hD'
      · exact False.elim (hne hDC.symm)
      · exact Or.inl (Earlier.head hD')
    · rcases List.mem_cons.mp hD with hDF | hD'
      · subst F; exact Or.inr (Earlier.head hC')
      · rcases ih hC' hD' with h | h
        · exact Or.inl (Earlier.tail h)
        · exact Or.inr (Earlier.tail h)

-- The head is processed last, so this bit handles edges toward later
-- positions in the original list. Reversing the list handles the others.
def rankBit (U : Formula) : List Formula → Formula
  | [] => bot
  | C :: cs =>
    let G := rankBit U cs
    disj G (conj C (neg (hubDiamond U G)))

theorem rankBit_ground (U : Formula) (hU : Ground U) (cs : List Formula)
    (hcs : ∀ C, C ∈ cs → Ground C) : Ground (rankBit U cs) := by
  induction cs with
  | nil => exact True.intro
  | cons C cs ih =>
    have hG := ih (fun D hD => hcs D (List.mem_cons.mpr (Or.inr hD)))
    exact ⟨hG, hcs C (by simp), ground_hubDiamond U _ hU hG⟩

theorem rankBit_support (R : W → W → Prop) (v : Nat → W → Prop) (U : Formula)
    (cs : List Formula) (x : W) : Sat R v x (rankBit U cs) →
    ∃ C, C ∈ cs ∧ Sat R v x C := by
  induction cs with
  | nil => intro h; exact False.elim h
  | cons C cs ih =>
    intro h
    rcases (sat_disj R v x (rankBit U cs) (conj C (neg (hubDiamond U (rankBit U cs))))).mp h with h | h
    · obtain ⟨D,hD,hDx⟩ := ih h
      exact ⟨D,List.mem_cons.mpr (Or.inr hD),hDx⟩
    · exact ⟨C,by simp,h.1⟩

theorem rankBit_tail (R : W → W → Prop) (v : Nat → W → Prop) (U C : Formula)
    (cs : List Formula) (x : W) (hn : ¬ Sat R v x C) :
    Sat R v x (rankBit U (C :: cs)) ↔ Sat R v x (rankBit U cs) := by
  change Sat R v x (disj (rankBit U cs) (conj C (neg (hubDiamond U (rankBit U cs))))) ↔ _
  rw [sat_disj]
  exact ⟨fun h => h.elim id (fun h => False.elim (hn h.1)), Or.inl⟩

-- Agreement is needed only on successors in the current list of classes.
-- This restriction permits the induction to discard the head class.
theorem rankBit_detect (R : W → W → Prop) (v : Nat → W → Prop) (U : Formula)
    {C D : Formula} {cs : List Formula} (h : Earlier C D cs)
    (hsep : Separated R v cs) (x y : W) (hx : Sat R v x C) (hy : Sat R v y D)
    (hxy : HubEdge R v U x y)
    (hag : ∀ z, HubEdge R v U x z → (∃ F, F ∈ cs ∧ Sat R v z F) →
      (Sat R v x (rankBit U cs) ↔ Sat R v z (rankBit U cs))) : False := by
  classical
  revert hsep hag
  induction h with
  | @head cs hD =>
    intro hsep hag
    let G := rankBit U cs
    let B := rankBit U (C :: cs)
    have hnG : ¬ Sat R v x G := by
      intro hG
      obtain ⟨F,hF,hFx⟩ := rankBit_support R v U cs x hG
      exact hsep.1 F hF x hx hFx
    have hny : ¬ Sat R v y C := fun hCy => hsep.1 D hD y hCy hy
    by_cases hB : Sat R v x B
    · have hBy := (hag y hxy ⟨D,List.mem_cons.mpr (Or.inr hD),hy⟩).mp hB
      have hGy := (rankBit_tail R v U C cs y hny).mp hBy
      have hnpre : ¬ Sat R v x (hubDiamond U G) := by
        rcases (sat_disj R v x G (conj C (neg (hubDiamond U G)))).mp hB with hg | hg
        · exact False.elim (hnG hg)
        · exact hg.2
      exact hnpre ((sat_hubDiamond R v U G x).mpr ⟨y,hxy,hGy⟩)
    · have hp : Sat R v x (hubDiamond U G) := by
        by_contra hn
        exact hB ((sat_disj R v x G (conj C (neg (hubDiamond U G)))).mpr (Or.inr ⟨hx,hn⟩))
      obtain ⟨z,hxz,hGz⟩ := (sat_hubDiamond R v U G x).mp hp
      obtain ⟨F,hF,hFz⟩ := rankBit_support R v U cs z hGz
      have hBz : Sat R v z B := (sat_disj R v z G (conj C (neg (hubDiamond U G)))).mpr (Or.inl hGz)
      exact hB ((hag z hxz ⟨F,List.mem_cons.mpr (Or.inr hF),hFz⟩).mpr hBz)
  | @tail F cs hcd ih =>
    intro hsep hag
    have hC := (earlier_mem hcd).1
    have hnx : ¬ Sat R v x F := fun hf => hsep.1 C hC x hf hx
    apply ih hsep.2
    intro z hz hclass
    obtain ⟨J,hJ,hJz⟩ := hclass
    have hnz : ¬ Sat R v z F := fun hf => hsep.1 J hJ z hf hJz
    exact (rankBit_tail R v U F cs x hnx).symm.trans
      ((hag z hz ⟨J,List.mem_cons.mpr (Or.inr hJ),hJz⟩).trans (rankBit_tail R v U F cs z hnz))

-- Both bits agreeing at the source and all positive radius-four hub
-- successors implies class preservation, without a two-step test.
theorem rank_class_agreement (R : W → W → Prop) (v : Nat → W → Prop) (U : Formula)
    (cs : List Formula) (hpart : IsPartition R v U cs) (hsep : Separated R v cs)
    (x y : W) (C : Formula) (hC : C ∈ cs) (hx : Sat R v x C) (hy : HubEdge R v U x y)
    (h1 : ∀ z, HubEdge R v U x z →
      (Sat R v x (rankBit U cs) ↔ Sat R v z (rankBit U cs)))
    (h2 : ∀ z, HubEdge R v U x z →
      (Sat R v x (rankBit U cs.reverse) ↔ Sat R v z (rankBit U cs.reverse))) : Sat R v y C := by
  classical
  obtain ⟨D,hD,hDy⟩ := hpart.1 y hy.1
  by_cases hCD : C = D
  · rw [hCD]; exact hDy
  · rcases earlier_total C D cs hCD hC hD with h | h
    · exact False.elim (rankBit_detect R v U h hsep x y hx hDy hy (fun z hz _ => h1 z hz))
    · exact False.elim (rankBit_detect R v U (earlier_reverse h) (separated_reverse R v cs hsep)
        x y hx hDy hy (fun z hz _ => h2 z hz))

def twoTerm (M : Nat) (P : Program) (fs : List Formula) : Formula :=
  let es := entries M P fs (hub M)
  disj (rankBit (hub M) (classes es)) (dataFormula es)

def secondTerm (M : Nat) (P : Program) (fs : List Formula) : Formula :=
  rankBit (hub M) (classes (entries M P fs (hub M))).reverse

theorem twoTerms_ground (M : Nat) (P : Program) (fs : List Formula)
    (hf : ∀ f, f ∈ fs → Ground f) : Ground (twoTerm M P fs) ∧ Ground (secondTerm M P fs) := by
  let es := entries M P fs (hub M)
  have he := entries_ground M P fs hf (hub M) (ground_hub M)
  have hc : ∀ C, C ∈ classes es → Ground C := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨e,he',rfl⟩
    exact (he e he').1
  exact ⟨⟨rankBit_ground _ (ground_hub M) _ hc, data_ground es he⟩,
    rankBit_ground _ (ground_hub M) _ (fun C hC => hc C (by simpa using hC))⟩

theorem twoTerms_work (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (a b : Config) (fs : List Formula)
    (ht : ∀ y f, f ∈ fs → Sat R v y f → Sat R v y (tracks M))
    (hent : Sat R v x (config M a) →
      (∀ f, f ∈ fs → Sat R v x (program M P f)) → Sat R v x (config M b)) :
    Sat R v x (instanceTwo M P a b (twoTerm M P fs) (secondTerm M P fs)) := by
  classical
  let es := entries M P fs (hub M)
  let G := rankBit (hub M) (classes es)
  let p := twoTerm M P fs
  let q := secondTerm M P fs
  have hpart := entries_partition R v M P fs (hub M)
  have hsep := entries_separated R v M P fs (hub M)
  have hG : ∀ y, Sat R v y G → Sat R v y (hub M) := by
    intro y hg
    obtain ⟨C,hC,hCy⟩ := rankBit_support R v (hub M) (classes es) y hg
    exact hpart.2.1 C hC y hCy
  have hphub : ∀ y, Sat R v y (hub M) → (Sat R v y p ↔ Sat R v y G) := by
    intro y hy
    change Sat R v y (disj G (dataFormula es)) ↔ Sat R v y G
    rw [sat_disj, sat_data]
    constructor
    · rintro (hg | ⟨e,he,hdata,_⟩)
      · exact hg
      · exact False.elim (tracks_not_hub R v y M
          (entries_data_tracks R v y M P fs (ht y) (hub M) e he hdata) hy)
    · exact Or.inl
  apply (sat_impl R v x _ _).mpr
  intro h
  change Sat R v x (hub M) ∧ Sat R v x (config M a) ∧ Sat R v x (program M P p) ∧
    Sat R v x (agree (hub M) p 4) ∧ Sat R v x (agree (hub M) q 4) ∧ Sat R v x top at h
  obtain ⟨hu,ha,hA,hag1,hag2,_⟩ := h
  by_contra hb
  obtain ⟨e,he,hxe,hbad⟩ := entries_failure R v x M P fs (hub M) hu (fun hall => hb (hent ha hall))
  have hp := (sat_agree R v x (hub M) p 4 hu).mp hag1
  have hq := (sat_agree R v x (hub M) q 4 hu).mp hag2
  have hg1 : ∀ y, HubEdge R v (hub M) x y → (Sat R v x G ↔ Sat R v y G) := by
    intro y hy
    exact (hphub x hu).symm.trans ((hp y (hubEdge_within hy) hy.1).trans (hphub y hy.1))
  have hg2 : ∀ y, HubEdge R v (hub M) x y → (Sat R v x q ↔ Sat R v y q) := by
    intro y hy
    exact hq y (hubEdge_within hy) hy.1
  have hclass : ∀ z, HubEdge R v (hub M) x z → Sat R v z e.1 := by
    intro z hz
    exact rank_class_agreement R v (hub M) (classes es) hpart hsep x z e.1
      (List.mem_map.mpr ⟨e,he,rfl⟩) hxe hz hg1 hg2
  have hlocal : ∀ y, Within R 3 x y → Sat R v y (tracks M) →
      (Sat R v y p ↔ Sat R v y e.2) := by
    intro y hy hty
    exact data_agrees R v x M P fs G e he hG hclass y hy hty
  exact hbad ((program_local_tracks R v x M P p e.2 hlocal).mp hA)

theorem reach_unifiable_two {P : Program} {a b : Config} (h : Reach P a b) :
    ∃ s : Nat → Formula, (∀ n, Ground (s n)) ∧ Valid.{u} (subst s (inputTwo P a b)) := by
  let M := typeCount P a b
  obtain ⟨fs,hg,ht,hent⟩ := reach_finite_instances.{u} M h
  let p := twoTerm M P fs
  let q := secondTerm M P fs
  let s : Nat → Formula := fun n => if n = 0 then p else q
  have hground := twoTerms_ground M P fs hg
  refine ⟨s, ?_, ?_⟩
  · intro n
    unfold s
    split
    · exact hground.1
    · exact hground.2
  · rw [subst_inputTwo]
    change Valid.{u} (instanceTwo M P a b (s 0) (s 1))
    have h0 : s 0 = p := rfl
    have h1 : s 1 = q := rfl
    rw [h0,h1]
    intro W R v x
    exact twoTerms_work R v x M P a b fs (ht W R v) (hent W R v x)

theorem reach_iff_unifiable_two (P : Program) (a b : Config) :
    Reach P a b ↔ Unifiable.{0} (inputTwo P a b) := by
  constructor
  · intro h
    obtain ⟨s,_,hs⟩ := reach_unifiable_two.{0} h
    exact ⟨s,hs⟩
  · exact unifiable_two_reach P a b

end KCounter.RankCompression
