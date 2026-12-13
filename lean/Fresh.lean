import Contacts

/- Sparse extensions and unavailable points without a degree cap.
   The fresh-edge calculation adapts PA757.FreshEdge and TwoEdge.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths
namespace PA757.Review
variable {α : Type*} [DecidableEq α] {H K : System α} {e : Finset α} {w p q : α}

theorem sparse_fresh (hs : Sparse H) (hw : w ∉ verts H) (hwe : w ∈ e)
    (hc : e.card = 3) : Sparse (insert e H) := by
  intro S hS
  rw [Finset.filter_insert]
  split
  next hsub =>
    have hwS := hsub hwe
    have hs' := Finset.card_le_card hsub
    have h := Finset.card_erase_of_mem hwS
    have hl := hs (S.erase w) (by omega)
    have hle : H.filter (· ⊆ S) ⊆ H.filter (· ⊆ S.erase w) := by
      intro f hf
      obtain ⟨hf,hfS⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨hf,fun x hx => Finset.mem_erase.mpr ⟨?_,hfS hx⟩⟩
      intro heq
      exact hw (heq ▸ mem_verts_of_mem hf hx)
    have hc' := Finset.card_le_card hle
    have hu := Finset.card_insert_le e (H.filter (· ⊆ S))
    omega
  next => exact hs _ hS

theorem inA_fresh (ha : InA H) (hw : w ∉ verts H)
    (hpw : p ≠ w) (hqw : q ≠ w) (hpq : p ≠ q) (hn : ¬ (adjGraph H).Adj p q) :
    InA (insert {p,q,w} H) := by
  refine ⟨IsL3_insert ha.1 ?_ ?_,F7Free_insert_of_fresh ha.2 (by simp) hw⟩
  · rw [Finset.card_insert_of_notMem (by simp [hpq,hpw]), Finset.card_pair hqw]
  intro f hf
  have hwf : w ∉ f := fun h => hw (mem_verts_of_mem hf h)
  have hne : p ∈ f → q ∈ f → False :=
    fun a b => hn (adj_iff_incident.mpr ⟨hpq, f, hf, a, b⟩)
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hxf,hxt⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyf,hyt⟩ := Finset.mem_inter.mp hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hxt hyt
  rcases hxt with rfl|rfl|rfl <;> rcases hyt with rfl|rfl|rfl
  all_goals first
    | rfl
    | exact (hwf (by assumption)).elim
    | exact (hne (by assumption) (by assumption)).elim

theorem two_unavailable [Infinite α] (ha : InA H) (hs : Sparse H)
    (hp : p ∈ verts H) (hq : q ∈ verts H) (hpq : p ≠ q)
    (up : ¬ Available H p) (uq : ¬ Available H q) : 6 ≤ slack H := by
  obtain ⟨K,hk,ht,hn,hu⟩ : ∃ K ⊆ H, tau K = tau H ∧ ¬ (adjGraph K).Adj p q ∧
      ∀ T, IsTauSet K T → p ∉ T ∧ q ∉ T := by
    by_cases had : (adjGraph H).Adj p q
    · obtain ⟨_,f,hf,hpf,hqf⟩ := adj_iff_incident.mp had
      have sub := Finset.erase_subset f H
      have a := ha.mono sub
      have hdp : del H {p} ⊆ H.erase f := by
        intro g hg
        obtain ⟨hg,hd⟩ := Finset.mem_filter.mp hg
        exact Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp hd (he.symm ▸ hpf)
          (Finset.mem_singleton_self _),hg⟩
      have ht : tau (H.erase f) = tau H := by
        have h1 := tau_mono ha.edges_nonempty sub
        have h2 := tau_mono a.edges_nonempty hdp
        have h3 := tau_del_of_forced ha.edges_nonempty (y := p)
          (fun T hT hx => up ⟨T,hT,hx⟩)
        omega
      refine ⟨_,sub,ht,?_,?_⟩
      · intro he
        obtain ⟨_,g,hg,hpg,hqg⟩ := adj_iff_incident.mp he
        exact (Finset.mem_erase.mp hg).1
          (eq_of_two_common ha.1 (sub hg) hf hpq hpg hqg hpf hqf)
      · intro T hT
        have hext : (f ∩ T).Nonempty → IsTauSet H T := by
          intro hh
          refine ⟨?_,hT.2.trans ht⟩
          intro g hg
          by_cases h : g=f
          · exact h.symm ▸ hh
          · exact hT.1 g (Finset.mem_erase.mpr ⟨h,hg⟩)
        exact ⟨fun hx => up ⟨_,hext ⟨p,Finset.mem_inter.mpr ⟨hpf,hx⟩⟩,hx⟩,
          fun hx => uq ⟨_,hext ⟨q,Finset.mem_inter.mpr ⟨hqf,hx⟩⟩,hx⟩⟩
    · exact ⟨H,Finset.Subset.refl _,rfl,had,fun T hT =>
        ⟨fun hx => up ⟨T,hT,hx⟩,fun hx => uq ⟨T,hT,hx⟩⟩⟩
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (verts H)
  have hyK : y ∉ verts K := fun h => hy (verts_mono hk h)
  have a := inA_fresh (ha.mono hk) hyK (fun h => hy (h ▸ hp))
    (fun h => hy (h ▸ hq)) hpq hn
  have cs := a.1.card3 _ (Finset.mem_insert_self _ _)
  have ss := sparse_fresh (sparse_subset hs hk) hyK (e:={p,q,y}) (by simp) cs
  have nn := slack_nonneg a ss
  have ht' := tau_insert_fresh_ge (ha.mono hk).edges_nonempty hyK
    (fun T hT => (hu T hT).1) (fun T hT => (hu T hT).2)
  have hv := Finset.card_le_card (verts_mono (Finset.insert_subset_insert
    (a:=({p,q,y} : Finset α)) hk))
  rw [add_leaf_verts hp hq y,Finset.card_insert_of_notMem hy] at hv
  have hm := Finset.card_le_card hk
  have hu' := Finset.card_insert_le ({p,q,y} : Finset α) K
  unfold slack at nn ⊢
  omega

section Real
variable {H K : System ℝ} {p q z y f : ℝ}

structure Admissible (H : System ℝ) : Prop where
  ha : InA H
  hs : Sparse H
  hq : NoQ8 H

theorem Admissible.sub (h : Admissible H) (sub : K ⊆ H) : Admissible K :=
  ⟨h.ha.mono sub,sparse_subset h.hs sub,fun g hg a b c d e f =>
    h.hq g hg (sub a) (sub b) (sub c) (sub d) (sub e) (sub f)⟩

theorem ap_admissible {F : Finset ℝ} (h : Erdos757EightFifteenths.Is45 (F : Set ℝ)) :
    Admissible (apEdges F) := ⟨apEdges_inA h,apEdges_sparse h,ap_noQ8 h⟩

theorem noQ8_fresh {e : Finset ℝ} (h : NoQ8 H) (hf : f ∉ verts H) (hfe : f ∈ e) :
    NoQ8 (insert e H) := by
  intro g hg e0 e1 e2 e3 e4 e5
  have two {i : Fin 8} {a b : Finset ℝ} (ha : a ∈ insert e H) (hb : b ∈ insert e H)
      (hai : g i ∈ a) (hbi : g i ∈ b) (hne : a ≠ b) : g i ≠ f := by
    intro he
    have hx : ∀ d ∈ insert e H, g i ∈ d → d = e := by
      intro d hd hid
      exact (Finset.mem_insert.mp hd).resolve_right (fun hh => hf (he ▸ mem_verts_of_mem hh hid))
    exact hne ((hx _ ha hai).trans (hx _ hb hbi).symm)
  have avoid : ∀ i, g i ≠ f := by
    intro i
    fin_cases i
    · apply two e0 e2 (by simp) (by simp)
      intro he
      have hh : g 2 ∈ ({g 0, g 4, g 5} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e1 e3 (by simp) (by simp)
      intro he
      have hh : g 3 ∈ ({g 1, g 5, g 6} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e0 e5 (by simp) (by simp)
      intro he
      have hh : g 0 ∈ ({g 1, g 7, g 2} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e0 e1 (by simp) (by simp)
      intro he
      have hh : g 0 ∈ ({g 1, g 3, g 4} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e1 e2 (by simp) (by simp)
      intro he
      have hh : g 1 ∈ ({g 0, g 4, g 5} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e2 e3 (by simp) (by simp)
      intro he
      have hh : g 0 ∈ ({g 1, g 5, g 6} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e3 e4 (by simp) (by simp)
      intro he
      have hh : g 1 ∈ ({g 0, g 6, g 7} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
    · apply two e4 e5 (by simp) (by simp)
      intro he
      have hh : g 0 ∈ ({g 1, g 7, g 2} : Finset ℝ) := by rw [← he]; simp
      simp [hg.eq_iff] at hh
  have old {i j k : Fin 8} (he : {g i,g j,g k} ∈ insert e H) : {g i,g j,g k} ∈ H := by
    refine (Finset.mem_insert.mp he).resolve_left ?_
    intro h'
    have := h'.symm ▸ hfe
    change f ∈ ({g i,g j,g k} : Finset ℝ) at this
    simp [(avoid i).symm,(avoid j).symm,(avoid k).symm] at this
  exact h g hg (old e0) (old e1) (old e2) (old e3) (old e4) (old e5)

theorem Admissible.fresh (a : Admissible H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (hy : y ∉ verts H) (hpq : p ≠ q) (hn : ¬ (adjGraph H).Adj p q) :
    Admissible (insert {p,q,y} H) := by
  have ha := inA_fresh a.ha hy (fun h => hy (h ▸ hp))
    (fun h => hy (h ▸ hq)) hpq hn
  exact ⟨ha,sparse_fresh a.hs hy (by simp) (ha.1.card3 _ (Finset.mem_insert_self _ _)),
    noQ8_fresh a.hq hy (by simp)⟩

/-- The sparse two-edge operation does not require low contacts. -/
theorem obstruction_grows (a : Admissible H) (c : Connected H)
    (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q) (hn : ¬ (adjGraph H).Adj p q)
    (ip : Incomp H z p) (iq : Incomp H z q) :
    ∃ K : System ℝ, Admissible K ∧ Connected K ∧
    (verts K).card = (verts H).card + 2 ∧ slack K ≤ slack H - 1 ∧ ∃ f, deg K f = 1 := by
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (verts H)
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (insert y (verts H))
  let K : System ℝ := insert {p,q,y} H
  let J : System ℝ := insert {y,z,w} K
  have hvK : verts K = insert y (verts H) := add_leaf_verts hp hq y
  have hyK : y ∈ verts K := hvK.symm ▸ Finset.mem_insert_self _ _
  have hzK : z ∈ verts K := hvK.symm ▸ Finset.mem_insert_of_mem hz
  have hwK : w ∉ verts K := hvK.symm ▸ hw
  have hwH : w ∉ verts H := fun h => hw (Finset.mem_insert_of_mem h)
  have hyz : y ≠ z := fun h => hy (h.symm ▸ hz)
  have hne : z ∉ ({p,q,y} : Finset ℝ) := by simp [hzp,hzq,hyz.symm]
  have hny : ¬ (adjGraph K).Adj y z := by
    intro h
    obtain ⟨_,e,he,hye,hze⟩ := adj_iff_incident.mp h
    rcases Finset.mem_insert.mp he with rfl|h
    · exact hne hze
    · exact hy (mem_verts_of_mem h hye)
  have haK : Admissible K := a.fresh hp hq hy hpq hn
  have haJ : Admissible J := haK.fresh hyK hzK hwK hyz hny
  have hcK : Connected K := c.add_fresh hp hy q
  have hcJ : Connected J := hcK.add_fresh hyK hwK z
  have hvJ : verts J = insert w (verts K) := add_leaf_verts hyK hzK w
  have hmJ : J.card = H.card + 2 := by
    dsimp [J,K]
    rw [Finset.card_insert_of_notMem (fresh_notMem hwK (by simp)),
      Finset.card_insert_of_notMem (fresh_notMem hy (by simp))]
  have htJ : tau H + 1 ≤ tau J := tau_insert_two_fresh_ge a.ha.edges_nonempty hy hwH ip iq
  have hv : (verts J).card = (verts H).card + 2 := by
    rw [hvJ,Finset.card_insert_of_notMem hwK,hvK,Finset.card_insert_of_notMem hy]
  refine ⟨J,haJ,hcJ,hv,?_,w,deg_fresh_leaf hwK (by simp)⟩
  unfold slack
  omega

def PairTool (H : System ℝ) : Prop :=
  ∀ z ∈ verts H, ∀ p ∈ verts H, ∀ q ∈ verts H, p ≠ q → ¬ (adjGraph H).Adj p q →
    Incomp H z p → Incomp H z q → False

theorem tool_tight (a : Admissible H) (c : Connected H) (hb : slack H = 0) : PairTool H := by
  intro z hz p hp q hq hpq hn ip iq
  have av := available a.ha a.hs (by omega) hz
  obtain ⟨K,ak,_,_,hk,_⟩ := obstruction_grows a c hz hp hq
    (av.ne_of_incomp ip) (av.ne_of_incomp iq) hpq hn ip iq
  have := slack_nonneg ak.ha ak.hs
  omega

def TightLeafInput : Prop :=
  ∀ K : System ℝ, Admissible K → Connected K → (verts K).card ≤ 67 →
    slack K = 0 → (∃ f, deg K f = 1) → (verts K).card = 3 ∨ (verts K).card = 10

theorem tool_positive (ht : TightLeafInput) (a : Admissible H) (c : Connected H)
    (hb : slack H = 1) (hs : (verts H).card ≤ 65) (h8 : (verts H).card ≠ 8) :
    PairTool H := by
  intro z hz p hp q hq hpq hn ip iq
  have av := available a.ha a.hs (by omega) hz
  obtain ⟨K,ak,ck,hv,hk,hl⟩ := obstruction_grows a c hz hp hq
    (av.ne_of_incomp ip) (av.ne_of_incomp iq) hpq hn ip iq
  have nn := slack_nonneg ak.ha ak.hs
  have h0 := sparse_count a.ha a.hs c.1
  have := ht K ak ck (by omega) (by omega) hl
  omega
end Real
#print axioms two_unavailable
#print axioms tool_tight
#print axioms tool_positive
end PA757.Review
