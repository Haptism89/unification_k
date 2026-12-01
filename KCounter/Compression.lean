module

public import KCounter.Occurrence

/-! Finite-instance compression. The selected ground formulas are constructed
    before any frame is quantified over. The partition uses the first failed
    instance (the original proof), rather than first missing configuration. -/
@[expose] public section

namespace KCounter.Compression
open Formula Machine Codes Simulation GroundSelector ReductionInput Occurrence
universe u
variable {W : Type u}

-- Each entry consists of its class and its associated data formula.
def entries (M : Nat) (P : Program) : List Formula → Formula → List (Formula × Formula)
  | [], D => [(D, bot)]
  | f :: fs, D => (conj D (neg (program M P f)), f) ::
      entries M P fs (conj D (program M P f))

def classes (es : List (Formula × Formula)) : List Formula := es.map Prod.fst

def dataFormula (es : List (Formula × Formula)) : Formula :=
  orList (es.map (fun e => conj e.2 (dia e.1)))

theorem ground_program (M : Nat) (P : Program) (f : Formula) (hf : Ground f) :
    Ground (program M P f) := by
  apply ground_andList
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  have h1 : Ground (L1 M f) := ⟨ground_track1 M, hf⟩
  have h2 : Ground (L2 M f) := ⟨ground_track2 M, hf⟩
  have hp1 : Ground (L1plus M f) := ⟨ground_track1 M, h1⟩
  have hp2 : Ground (L2plus M f) := ⟨ground_track2 M, h2⟩
  have hz1 := ground_num (track1 M) (ground_track1 M) 0
  have hz2 := ground_num (track2 M) (ground_track2 M) 0
  cases i with
  | mk s t act =>
    cases act with
    | inc1 => exact ⟨ground_obs M s _ _ h1 h2, ground_obs M t _ _ hp1 h2⟩
    | dec1 => exact ⟨ground_obs M s _ _ hp1 h2, ground_obs M t _ _ h1 h2⟩
    | zero1 => exact ⟨ground_obs M s _ _ hz1 h2, ground_obs M t _ _ hz1 h2⟩
    | inc2 => exact ⟨ground_obs M s _ _ h1 h2, ground_obs M t _ _ h1 hp2⟩
    | dec2 => exact ⟨ground_obs M s _ _ h1 hp2, ground_obs M t _ _ h1 h2⟩
    | zero2 => exact ⟨ground_obs M s _ _ h1 hz2, ground_obs M t _ _ h1 hz2⟩

theorem entries_ground (M : Nat) (P : Program) (fs : List Formula)
    (hf : ∀ f, f ∈ fs → Ground f) : ∀ D, Ground D →
    ∀ e, e ∈ entries M P fs D → Ground e.1 ∧ Ground e.2 := by
  induction fs with
  | nil =>
    intro D hD e he
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact ⟨hD, True.intro⟩
  | cons f fs ih =>
    intro D hD e he
    have hfg := hf f (by simp)
    have hA := ground_program M P f hfg
    change e ∈ (conj D (neg (program M P f)), f) ::
      entries M P fs (conj D (program M P f)) at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨hD, hA⟩, hfg⟩
    · exact ih (fun g hg => hf g (List.mem_cons.mpr (Or.inr hg))) (conj D (program M P f))
        ⟨hD, hA⟩ e he

theorem entries_data_tracks (R : W → W → Prop) (v : Nat → W → Prop)
    (x : W) (M : Nat) (P : Program) (fs : List Formula)
    (hf : ∀ f, f ∈ fs → Sat R v x f → Sat R v x (tracks M)) :
    ∀ D e, e ∈ entries M P fs D → Sat R v x e.2 → Sat R v x (tracks M) := by
  induction fs with
  | nil =>
    intro D e he hs
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact False.elim hs
  | cons f fs ih =>
    intro D e he hs
    change e ∈ (conj D (neg (program M P f)), f) ::
      entries M P fs (conj D (program M P f)) at he
    rcases List.mem_cons.mp he with rfl | he
    · exact hf f (by simp) hs
    · exact ih (fun g hg => hf g (List.mem_cons.mpr (Or.inr hg))) _ e he hs

-- All classes are contained in the domain, cover it, and are pairwise
-- disjoint in the stronger sense of uniqueness of the selected pair.
theorem entries_domain (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (fs : List Formula) : ∀ D e,
    e ∈ entries M P fs D → Sat R v x e.1 → Sat R v x D := by
  induction fs with
  | nil =>
    intro D e he hs
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
    subst e
    exact hs
  | cons f fs ih =>
    intro D e he hs
    change e ∈ (conj D (neg (program M P f)), f) ::
      entries M P fs (conj D (program M P f)) at he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs.1
    · exact (ih _ e he hs).1

theorem entries_cover (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (fs : List Formula) : ∀ D,
    Sat R v x D → ∃ e, e ∈ entries M P fs D ∧ Sat R v x e.1 := by
  classical
  induction fs with
  | nil => intro D hD; exact ⟨(D,bot), by simp [entries], hD⟩
  | cons f fs ih =>
    intro D hD
    by_cases hA : Sat R v x (program M P f)
    · obtain ⟨e, he, hs⟩ := ih (conj D (program M P f)) ⟨hD,hA⟩
      exact ⟨e, List.mem_cons.mpr (Or.inr he), hs⟩
    · exact ⟨(conj D (neg (program M P f)),f), List.mem_cons.mpr (Or.inl rfl), ⟨hD,hA⟩⟩

theorem entries_unique (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (fs : List Formula) : ∀ D e g,
    e ∈ entries M P fs D → g ∈ entries M P fs D →
    Sat R v x e.1 → Sat R v x g.1 → e = g := by
  induction fs with
  | nil =>
    intro D e g he hg _ _
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he hg
    exact he.trans hg.symm
  | cons f fs ih =>
    intro D e g he hg hxe hxg
    change e ∈ (conj D (neg (program M P f)),f) :: entries M P fs (conj D (program M P f)) at he
    change g ∈ (conj D (neg (program M P f)),f) :: entries M P fs (conj D (program M P f)) at hg
    rcases List.mem_cons.mp he with rfl | he
    · rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact False.elim (hxe.2 (entries_domain R v x M P fs _ g hg hxg).2)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact False.elim (hxg.2 (entries_domain R v x M P fs _ e he hxe).2)
      · exact ih _ e g he hg hxe hxg

theorem entries_failure (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (fs : List Formula) : ∀ D,
    Sat R v x D → (¬ ∀ f, f ∈ fs → Sat R v x (program M P f)) →
    ∃ e, e ∈ entries M P fs D ∧ Sat R v x e.1 ∧ ¬ Sat R v x (program M P e.2) := by
  classical
  induction fs with
  | nil =>
    intro D _ hn
    exact False.elim (hn (by intro f hf; simp at hf))
  | cons f fs ih =>
    intro D hD hn
    by_cases hA : Sat R v x (program M P f)
    · have ht : ¬ ∀ g, g ∈ fs → Sat R v x (program M P g) := by
        intro hh
        apply hn
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hA
        · exact hh g hg
      obtain ⟨e, he, hs, hbad⟩ := ih (conj D (program M P f)) ⟨hD,hA⟩ ht
      exact ⟨e, List.mem_cons.mpr (Or.inr he), hs, hbad⟩
    · exact ⟨(conj D (neg (program M P f)),f), List.mem_cons.mpr (Or.inl rfl), ⟨hD,hA⟩, hA⟩

theorem entries_partition (R : W → W → Prop) (v : Nat → W → Prop)
    (M : Nat) (P : Program) (fs : List Formula) (D : Formula) :
    IsPartition R v D (classes (entries M P fs D)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := entries_cover R v x M P fs D hx
    exact ⟨e.1, List.mem_map.mpr ⟨e, he, rfl⟩, hxe⟩
  · intro C hC x hx
    rcases List.mem_map.mp hC with ⟨e, he, rfl⟩
    exact entries_domain R v x M P fs D e he hx
  · intro C F hC hF x hCx hFx
    rcases List.mem_map.mp hC with ⟨e, he, rfl⟩
    rcases List.mem_map.mp hF with ⟨g, hg, rfl⟩
    exact congrArg Prod.fst (entries_unique R v x M P fs D e g he hg hCx hFx)

theorem data_ground (es : List (Formula × Formula))
    (h : ∀ e, e ∈ es → Ground e.1 ∧ Ground e.2) : Ground (dataFormula es) := by
  apply ground_orList
  intro g hg
  rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
  exact ⟨(h e he).2, (h e he).1⟩

theorem sat_data (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (es : List (Formula × Formula)) : Sat R v x (dataFormula es) ↔
    ∃ e, e ∈ es ∧ Sat R v x e.2 ∧ ∃ y, R x y ∧ Sat R v y e.1 := by
  unfold dataFormula
  rw [sat_orList]
  constructor
  · rintro ⟨g,hg,hs⟩
    rcases List.mem_map.mp hg with ⟨e,he,rfl⟩
    exact ⟨e,he,hs.1,hs.2⟩
  · rintro ⟨e,he,hf,hy⟩
    exact ⟨conj e.2 (dia e.1), List.mem_map.mpr ⟨e,he,rfl⟩, hf,hy⟩

-- Generic synchronization of the data component. The selector may be any
-- formula G supported on hubs, as long as all relevant hubs keep the class.
theorem data_agrees (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (fs : List Formula) (G : Formula)
    (e : Formula × Formula) (he : e ∈ entries M P fs (hub M))
    (hG : ∀ y, Sat R v y G → Sat R v y (hub M))
    (hclass : ∀ z, HubEdge R v (hub M) x z → Sat R v z e.1)
    (y : W) (hy : Within R 3 x y) (ht : Sat R v y (tracks M)) :
    Sat R v y (disj G (dataFormula (entries M P fs (hub M)))) ↔ Sat R v y e.2 := by
  have hret : ∀ z, R y z → Sat R v z (hub M) → HubEdge R v (hub M) x z := by
    intro z hyz hz
    obtain ⟨n,hn,hp⟩ := hy
    have hpath : Path R (n+1) x z := path_append hp (Path.cons hyz (Path.nil z))
    have hmem : n+1 ∈ [1,2,3,4] := by
      have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide
    exact ⟨hz,n+1,hmem,hpath⟩
  rw [sat_disj, sat_data]
  constructor
  · intro h
    rcases h with hg | ⟨g,hg,hdata,z,hyz,hzc⟩
    · exact False.elim (tracks_not_hub R v y M ht (hG y hg))
    · have hz := entries_domain R v z M P fs (hub M) g hg hzc
      have hze := hclass z (hret z hyz hz)
      have eq := entries_unique R v z M P fs (hub M) g e hg he hzc hze
      cases eq
      exact hdata
  · intro hd
    obtain ⟨z,hyz,hz⟩ := tracks_return R v y M ht
    exact Or.inr ⟨e,he,hd,z,hyz,hclass z (hret z hyz hz)⟩

-- The one-variable unifier, expressed as a finite formula.
def oneTerm (M : Nat) (P : Program) (fs : List Formula) : Formula :=
  let es := entries M P fs (hub M)
  disj (selector (hub M) (classes es)) (dataFormula es)

theorem oneTerm_ground (M : Nat) (P : Program) (fs : List Formula)
    (hf : ∀ f, f ∈ fs → Ground f) : Ground (oneTerm M P fs) := by
  let es := entries M P fs (hub M)
  have hg := entries_ground M P fs hf (hub M) (ground_hub M)
  have hc : ∀ C, C ∈ classes es → Ground C := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨e, he, rfl⟩
    exact (hg e he).1
  exact ⟨selector_ground (hub M) (classes es) (ground_hub M) hc, data_ground es hg⟩

theorem oneTerm_works (R : W → W → Prop) (v : Nat → W → Prop) (x : W)
    (M : Nat) (P : Program) (a b : Config) (fs : List Formula)
    (ht : ∀ y f, f ∈ fs → Sat R v y f → Sat R v y (tracks M))
    (hent : Sat R v x (config M a) →
      (∀ f, f ∈ fs → Sat R v x (program M P f)) → Sat R v x (config M b)) :
    Sat R v x (instanceOne M P a b (oneTerm M P fs)) := by
  classical
  let es := entries M P fs (hub M)
  let G := selector (hub M) (classes es)
  let p := oneTerm M P fs
  have hpart := entries_partition R v M P fs (hub M)
  have hG := (selector_spec R v (hub M) (classes es) hpart).1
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
    Sat R v x (agree (hub M) p 8) ∧ Sat R v x top at h
  obtain ⟨hu,ha,hA,hag,_⟩ := h
  by_contra hb
  obtain ⟨e,he,hxe,hbad⟩ := entries_failure R v x M P fs (hub M) hu (fun hall => hb (hent ha hall))
  have hp := agree8_agrees2 R v (hub M) p x hu hag
  have hg : Selector.Agrees2 (HubEdge R v (hub M)) (fun y => Sat R v y G) x := by
    constructor
    · intro y hy
      exact (hphub x hu).symm.trans ((hp.1 y hy).trans (hphub y hy.1))
    · intro y z hy hz
      exact (hphub x hu).symm.trans ((hp.2 y z hy hz).trans (hphub z hz.1))
  have hclass : ∀ z, HubEdge R v (hub M) x z → Sat R v z e.1 := by
    intro z hz
    exact selector_class_agreement R v (hub M) (classes es) hpart x z hu e.1
      (List.mem_map.mpr ⟨e,he,rfl⟩) hxe hz hg
  have hlocal : ∀ y, Within R 3 x y → Sat R v y (tracks M) →
      (Sat R v y p ↔ Sat R v y e.2) := by
    intro y hy hty
    exact data_agrees R v x M P fs G e he hG hclass y hy hty
  exact hbad ((program_local_tracks R v x M P p e.2 hlocal).mp hA)

theorem reach_unifiable_one {P : Program} {a b : Config} (h : Reach P a b) :
    ∃ s : Nat → Formula, (∀ n, Ground (s n)) ∧ Valid.{u} (subst s (inputOne P a b)) := by
  let M := typeCount P a b
  obtain ⟨fs,hg,ht,hent⟩ := reach_finite_instances.{u} M h
  let p := oneTerm M P fs
  refine ⟨fun _ => p, fun _ => oneTerm_ground M P fs hg, ?_⟩
  rw [subst_inputOne]
  intro W R v x
  exact oneTerm_works R v x M P a b fs (ht W R v) (hent W R v x)

end KCounter.Compression
