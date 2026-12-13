import Simultaneous
/- Minimum covers, tight components and four-link obstructions.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths
namespace PA757.Review
variable {α : Type*} [DecidableEq α] {H K D C : System α} {x : α} {T e f : Finset α}

theorem minimum_support (ht : IsTauSet H T) : T ⊆ verts H := by
  have tr : IsTransversal H (T ∩ verts H) := by
    intro g hg
    obtain ⟨y,hy⟩ := ht.1 g hg
    obtain ⟨yg,yt⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨yg,Finset.mem_inter.mpr ⟨yt,edge_subset_verts hg yg⟩⟩⟩
  have eq : T ∩ verts H = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (ht.2.trans_le (tau_le_card tr))
  exact Finset.inter_eq_left.mp eq

theorem spoke (he : e ∈ H \ del H {x}) : x ∈ e := by
  obtain ⟨he,n⟩ := Finset.mem_sdiff.mp he
  by_contra hx
  exact n (Finset.mem_filter.mpr ⟨he,Finset.disjoint_singleton_right.mpr hx⟩)

theorem link_disjoint (ha : InA H) {e f : Finset α}
    (he : e ∈ H \ del H {x}) (hf : f ∈ H \ del H {x}) (ne : e ≠ f) :
    Disjoint (e ∩ verts (del H {x})) (f ∩ verts (del H {x})) := by
  apply Finset.disjoint_left.mpr
  intro y hy hz
  obtain ⟨ye,yv⟩ := Finset.mem_inter.mp hy
  have yx : y ≠ x := fun eq => Finset.disjoint_left.mp (disjoint_verts_del H {x}) yv
    (Finset.mem_singleton.mpr eq)
  exact ne (eq_of_two_common ha.1 (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp hf).1
    yx ye (spoke he) (Finset.mem_inter.mp hz).1 (spoke hf))

variable [Infinite α]

theorem proper_drop (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 1) (sub : K ⊂ H) :
    tau K < tau H := by
  have := sparse_inequality (ha.mono sub.1) (sparse_subset hs sub.1)
  have := Finset.card_lt_card sub
  have := Finset.card_le_card (verts_mono sub.1)
  unfold slack at hb
  omega

theorem available (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 4) (hx : x ∈ verts H) :
    Available H x := by
  by_contra bad
  have sub := del_subset H {x}
  have := unavailable_penalty ha hx bad (sparse_inequality (ha.mono sub) (sparse_subset hs sub))
  unfold slack at hb
  omega

theorem cut_free (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 1) (c : Connected H) :
    CutFree H := by
  refine ⟨c.1,?_⟩
  intro A B na nb dis eq
  have one := c.2 A B na nb dis eq
  by_contra! lt
  obtain ⟨x,hx⟩ := Finset.card_pos.mp one
  obtain ⟨xa,xb⟩ := Finset.mem_inter.mp hx
  have sub : A ⊆ H := eq ▸ Finset.subset_union_left
  have sub' : B ⊆ H := eq ▸ Finset.subset_union_right
  have aa := ha.mono sub
  have ab := ha.mono sub'
  have sa := sparse_subset hs sub
  have sb := sparse_subset hs sub'
  have h0 := slack_nonneg aa sa
  have h1 := slack_nonneg ab sb
  have t := tau_union_le aa ab
  have m := Finset.card_union_of_disjoint dis
  have n := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [← verts_union,eq] at n
  rw [eq] at t m
  unfold slack at h0 h1 hb
  have al : slack A ≤ 4 := by unfold slack;omega
  have bl : slack B ≤ 4 := by unfold slack;omega
  have ts := tau_union_saving (available aa sa al xa) (available ab sb bl xb)
  rw [eq] at ts
  omega

theorem every_proper_demand (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 1)
    (hd : D ⊂ linkDemands H (del H {x})) : CanMeet (del H {x}) D := by
  obtain ⟨P,hP⟩ := Finset.sdiff_nonempty.mpr hd.2
  obtain ⟨hp,np⟩ := Finset.mem_sdiff.mp hP
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hp
  obtain ⟨eh,en⟩ := Finset.mem_sdiff.mp he
  have sub : del H {x} ⊆ H.erase e := by
    intro g hg
    exact Finset.mem_erase.mpr ⟨fun h => en (h ▸ hg),del_subset H {x} hg⟩
  have a := ha.mono (Finset.erase_subset e H)
  obtain ⟨U,hu,_⟩ := exists_tauSet a.edges_nonempty
  have ht : IsTauSet (del H {x}) U := by
    have := proper_drop ha hs hb (Finset.erase_ssubset eh)
    have := tau_le_tau_del_add_one ha.edges_nonempty x
    have := tau_mono a.edges_nonempty sub
    exact ⟨fun g hg => hu.1 g (sub hg),hu.2.trans (by omega)⟩
  refine ⟨U,ht,?_⟩
  intro Q hq
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp (hd.1 hq)
  have ne : f ≠ e := fun eq => np (eq ▸ hq)
  obtain ⟨y,hy⟩ := hu.1 f (Finset.mem_erase.mpr ⟨ne,(Finset.mem_sdiff.mp hf).1⟩)
  obtain ⟨yf,yu⟩ := Finset.mem_inter.mp hy
  exact ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨yf,minimum_support ht yu⟩,yu⟩⟩

theorem four_links (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 1) (dx : deg H x = 4) :
    let F := del H {x}
    let L := linkDemands H F
    L.card = 4 ∧
    (∀ P ∈ L, P.card = 2 ∧ ∀ p ∈ P, ∀ q ∈ P, ¬ (adjGraph F).Adj p q) ∧
    (∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → Disjoint P Q) ∧
    ¬ CanMeet F L ∧ ∀ D ⊂ L, CanMeet F D := by
  have hi : HighSet H {x} := by simp [HighSet,dx]
  have iso := (deletion ha hs hb hi).2.2.2.2
  have hx := mem_verts_of_deg_pos (show 0 < deg H x by omega)
  have pair := fun {P} h => single_links_are_pairs (P:=P) ha hx (by rw [iso];simp) h
  have inj : Set.InjOn (fun g : Finset α => g ∩ verts (del H {x})) ↑(H \ del H {x}) := by
    intro e he f hf eq
    by_contra ne
    have dis := link_disjoint ha he hf ne
    change e ∩ verts (del H {x}) = f ∩ verts (del H {x}) at eq
    have h2 := pair (linkDemands_mem.mpr ⟨e,he,rfl⟩)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e ∩ verts (del H {x})).card by omega)
    exact Finset.disjoint_left.mp dis hy (eq ▸ hy)
  refine ⟨(Finset.card_image_of_injOn inj).trans ((single_loss_eq H x).trans dx),?_,?_,
    (available ha hs (by omega) hx).not_meet_links ha (Finset.Subset.refl _),
    fun _ h => every_proper_demand ha hs hb h⟩
  · intro P hP
    exact ⟨pair hP,fun _ hp _ hq => linkDemands_nonadj ha (del_subset H {x}) hP hp hq⟩
  intro P hP Q hQ ne
  obtain ⟨e,he,rfl⟩ := linkDemands_mem.mp hP
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp hQ
  exact link_disjoint ha he hf (by rintro rfl;exact ne rfl)

theorem component_inputs (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 1)
    (sub : Subcubic H) (hc : C ∈ comps H) :
    InA C ∧ Sparse C ∧ Subcubic C ∧ Noncubic C ∧ CutFree C ∧
      0 ≤ slack C ∧ slack C ≤ 1 ∧ C.card + 2 ≤ (verts C).card ∧
      ((verts C).card : ℤ) ≤ C.card + 4 + 3 * slack C := by
  have le := (isClosedIn_of_mem_comps hc).1
  have a := ha.mono le
  have s := sparse_subset hs le
  have c := connected_component ha hc
  have d : Subcubic C := fun x => (deg_mono le x).trans (sub x)
  have n := noncubic_of_sparse a s c.1
  have pos : ∀ K ∈ comps H, 0 ≤ slack K := by
    intro K hk
    have sk := (isClosedIn_of_mem_comps hk).1
    exact slack_nonneg (ha.mono sk) (sparse_subset hs sk)
  have b := (Finset.single_le_sum pos hc).trans ((add_slack ha).le.trans hb)
  have cf := cut_free a s b c
  refine ⟨a,s,d,n,cf,pos C hc,b,sparse_count a s c.1,?_⟩
  have u := subcubic_bound C a d n cf
  unfold U at u
  rw [c.ncomp_eq_one a] at u
  unfold slack
  omega
#check @four_links
#print axioms four_links
#check @component_inputs
#print axioms component_inputs
end PA757.Review
