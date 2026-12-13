import Satellite
/- The two satellite components supply a two-point completion once the
   original two contacts are taken. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H F D P A B C : sys} {I : Finset ℝ} {x p : ℝ} {e f g h : link}

theorem single_contains (hc : C.card = 1) (hp : p ∈ verts C) (he : e ∈ C) : p ∈ e := by
  obtain ⟨f,hf,hpf⟩ := in_verts_iff.mp hp
  exact Finset.card_le_one.mp hc.le _ hf _ he ▸ hpf

theorem Demands.cross_satellites (s : Demands F D) (ht : Tools F D)
    (h3 : (touched F D).card = 3) (h : (touched F D).erase P = {A,B})
    (ne : A ≠ B) (he : e ∈ D \ seen F D P) :
    A ∈ meetingPieces F e ∧ B ∈ meetingPieces F e := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  have sub : meetingPieces F e ⊆ (touched F D).erase P := by
    intro C hc
    exact Finset.mem_erase.mpr ⟨fun eq => hn (seen_iff.mpr ⟨he,eq ▸ hc⟩),met_from_touch he hc⟩
  rw [h] at sub
  have eq := Finset.eq_of_subset_of_card_le sub
    (by rw [Finset.card_pair ne,s.cross_count ht h3 he])
  rw [eq]
  simp

namespace Stage
variable (d : Stage H I P)
include d

theorem spoke_new (hx : x ∈ I) (he : e ∈ spokes H x) : e ∉ P := by
  intro h
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp ((isClosedIn_of_mem_comps d.hp).1 h)).2
    (spokes_iff.mp he).2 hx

omit d in
theorem add_spoke (k : Raised (del H (I \ {x})) (del H I) D x) (he : e ∈ D) :
    insert x e ∈ spokes H x :=
  spokes_iff.mpr ⟨del_subset _ _ (k.add _ he),Finset.mem_insert_self _ _⟩

theorem completion (hx : x ∈ I) (k : Raised (del H (I \ {x})) (del H I) D x)
    (ht : Tools (del H I) D) (hp : P ∈ touched (del H I) D)
    (h3 : (touched (del H I) D).card = 3)
    (eq : touched (del H I) D = fan H I x)
    (hab : satellites H I P x = {A,B}) (ne : A ≠ B) :
    Bridge P (extension H I P x) := by
  let F := del H I
  have es : (touched F D).erase P = {A,B} := by rw [eq]; exact hab
  obtain ⟨h2,hs⟩ := k.s.trio ht hp d.bp h3
  have ca := hs A (by rw [es]; simp)
  have cb := hs B (by rw [es]; simp)
  have hc := Finset.card_sdiff_add_card_eq_card (seen_sub (F:=F) (D:=D) (C:=P))
  have hd := k.s.card
  obtain ⟨g,h,_,hgh⟩ := Finset.card_eq_two.mp (show (D \ seen F D P).card = 2 by
    change (D \ seen (del H I) D P).card = 2
    dsimp only [F] at hc
    omega)
  have ga := (k.s.cross_satellites ht h3 es ne (show g ∈ D \ seen F D P by rw [hgh]; simp)).1
  have hb := (k.s.cross_satellites ht h3 es ne (show h ∈ D \ seen F D P by rw [hgh]; simp)).2
  obtain ⟨a,ha,ha'⟩ := met_point ga
  obtain ⟨b,hb,hb'⟩ := met_point hb
  obtain ⟨e,f,_,hef⟩ := Finset.card_eq_two.mp h2
  obtain ⟨he,heP⟩ := seen_iff.mp (show e ∈ seen F D P by rw [hef]; simp)
  obtain ⟨hf,hfP⟩ := seen_iff.mp (show f ∈ seen F D P by rw [hef]; simp)
  obtain ⟨p,hp,hp'⟩ := met_point heP
  obtain ⟨q,hq,hq'⟩ := met_point hfP
  have se := add_spoke k he
  have sf := add_spoke k hf
  refine ⟨p,hp',q,hq',⟨_,Finset.mem_union_left _ se,d.spoke_new hx se,
      Finset.mem_insert_of_mem hp⟩,⟨_,Finset.mem_union_left _ sf,d.spoke_new hx sf,
      Finset.mem_insert_of_mem hq⟩,?_⟩
  intro T hpt hqt
  refine ⟨{a,b},?_,?_⟩
  · have := Finset.card_insert_le a ({b} : Finset ℝ)
    simpa using this
  intro E hE
  rcases Finset.mem_union.mp hE with hE|hE
  · obtain ⟨hE,hxE⟩ := spokes_iff.mp hE
    have hs : ({x} : Finset ℝ) ⊆ I := Finset.singleton_subset_iff.mpr hx
    have hh := spoke_survives d.hi (Finset.mem_singleton_self x) hs hE hxE
    have hn : E ∉ del H I := fun h' => Finset.disjoint_left.mp (Finset.mem_filter.mp h').2 hxE hx
    obtain ⟨L,hL,rfl⟩ := k.all _ hh hn
    by_cases hL' : L ∈ seen F D P
    · rw [hef] at hL'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hL'
      rcases hL' with rfl|rfl
      · exact ⟨p,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hp,Finset.mem_union_right _ hpt⟩⟩
      · exact ⟨q,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hq,Finset.mem_union_right _ hqt⟩⟩
    have hL'' : L ∈ D \ seen F D P := Finset.mem_sdiff.mpr ⟨hL,hL'⟩
    rw [hgh] at hL''
    simp only [Finset.mem_insert,Finset.mem_singleton] at hL''
    rcases hL'' with rfl|rfl
    · exact ⟨a,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ha,by simp⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hb,by simp⟩⟩
  · obtain ⟨C,hC,hEC⟩ := Finset.mem_biUnion.mp hE
    rw [hab] at hC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with rfl|rfl
    · exact ⟨a,Finset.mem_inter.mpr ⟨single_contains ca ha' hEC,by simp⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨single_contains cb hb' hEC,by simp⟩⟩

theorem bridge (tr : TightThrough 67) (np : (verts P).card ≠ 8) (hx : x ∈ I)
    (hc : (satellites H I P x).card = 2) : Bridge P (extension H I P x) := by
  obtain ⟨A,B,ne,eq⟩ := Finset.card_eq_two.mp hc
  have ha : A ∈ satellites H I P x := by rw [eq]; simp
  obtain ⟨hne,hA,_⟩ := sat_iff.mp ha
  obtain ⟨D,k,h⟩ := d.single hx
  have hp := d.pf hx
  have h3 : (touched (del H I) D).card = 3 := by
    rw [h,← Finset.card_erase_add_one hp]
    change (satellites H I P x).card + 1 = 3
    omega
  exact d.completion hx k (d.tools_of_other tr np hA hne h) (by rw [h]; exact hp)
    h3 h eq ne
end Stage
#print axioms Stage.bridge
end PA757.Review
