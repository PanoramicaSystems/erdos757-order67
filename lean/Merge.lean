import Stage
/- The component obtained after any subfamily of restorations, with
   exact counts. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H P C F K : sys} {I J S : Finset ℝ} {x y : ℝ} {e : link}

theorem component_of_edge (a : InA F) (he : e ∈ F) : ∃ C ∈ comps F, e ∈ C := by
  have hh := he
  rw [← biUnion_comps a.edges_nonempty] at hh
  exact Finset.mem_biUnion.mp hh

theorem comps_merged (ha : InA F) {U : Finset sys} (hs : U ⊆ comps F) :
    comps (U.biUnion id) = U := by
  have sub : U.biUnion id ⊆ F := by
    intro e he
    obtain ⟨C,hC,h⟩ := Finset.mem_biUnion.mp he
    exact (isClosedIn_of_mem_comps (hs hC)).1 h
  have hcomp : U ⊆ comps (U.biUnion id) := fun C hC =>
    mem_comps_intermediate ha (hs hC) (fun e he => Finset.mem_biUnion.mpr ⟨C,hC,he⟩) sub
  apply Finset.Subset.antisymm _ hcomp
  intro C hc
  obtain ⟨e,he⟩ := nonempty_of_mem_comps hc
  obtain ⟨B,hB,h⟩ := Finset.mem_biUnion.mp ((isClosedIn_of_mem_comps hc).1 he)
  by_cases heq : C = B
  · exact heq.symm ▸ hB
  exact (Finset.disjoint_left.mp
    (disjoint_of_comps (ha.mono sub).edges_nonempty hc (hcomp hB) heq) he h).elim

noncomputable def zone (H : sys) (I : Finset ℝ) (P : sys) (S : Finset ℝ) :=
  grow P S (extension H I P)

theorem zone_iff : e ∈ zone H I P S ↔
    (∃ C ∈ pieces H I P S, e ∈ C) ∨ ∃ x ∈ S, e ∈ spokes H x := by
  unfold zone grow extension
  simp only [Finset.mem_union,Finset.mem_biUnion,id_eq,pieces_iff]
  constructor
  · rintro (he|⟨x,hx,h|⟨C,hC,he⟩⟩)
    · exact Or.inl ⟨P,Or.inl rfl,he⟩
    · exact Or.inr ⟨x,hx,h⟩
    · exact Or.inl ⟨C,Or.inr ⟨x,hx,hC⟩,he⟩
  · rintro (⟨C,rfl|⟨x,hx,hC⟩,he⟩|⟨x,hx,h⟩)
    · exact Or.inl he
    · exact Or.inr ⟨x,hx,Or.inr ⟨C,hC,he⟩⟩
    · exact Or.inr ⟨x,hx,Or.inl h⟩

theorem zone_part (hc : C ∈ pieces H I P S) : C ⊆ zone H I P S :=
  fun _ he => zone_iff.mpr (Or.inl ⟨C,hc,he⟩)
theorem zone_start : P ⊆ zone H I P S := Finset.subset_union_left
theorem zone_spoke (hx : x ∈ S) : spokes H x ⊆ zone H I P S :=
  fun _ he => zone_iff.mpr (Or.inr ⟨x,hx,he⟩)
theorem fan_piece (hx : x ∈ S) (hc : C ∈ fan H I x) : C ∈ pieces H I P S := by
  by_cases h : C = P
  · exact pieces_iff.mpr (Or.inl h)
  exact pieces_iff.mpr (Or.inr ⟨x,hx,Finset.mem_erase.mpr ⟨h,hc⟩⟩)

namespace Stage
variable (d : Stage H I P)
include d

theorem piece_sub : pieces H I P S ⊆ comps (del H I) := by
  intro C hc
  rcases pieces_iff.mp hc with rfl|⟨x,_,hC⟩
  · exact d.hp
  exact (sat_iff.mp hC).2.1

theorem piece_old (hc : C ∈ pieces H I P S) : C ⊆ del H I :=
  (isClosedIn_of_mem_comps (d.piece_sub hc)).1

theorem zone_sub (hs : S ⊆ I) : zone H I P S ⊆ del H (I \ S) := by
  intro e he
  rcases zone_iff.mp he with ⟨C,hC,h⟩|⟨x,hx,h⟩
  · exact earlier_del Finset.sdiff_subset (d.piece_old hC h)
  exact d.star_in hs hx h

theorem zone_closed (hs : S ⊆ I) : IsClosedIn (del H (I \ S)) (zone H I P S) := by
  refine ⟨d.zone_sub hs,?_⟩
  intro e he hd
  rcases split_del he with old|⟨x,hx,hxe⟩
  · obtain ⟨C,hC,heC⟩ := component_of_edge d.residual.ha old
    obtain ⟨y,hye,hy⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨f,hf,hyf⟩ := in_verts_iff.mp hy
    rcases zone_iff.mp hf with ⟨B,hB,hfB⟩|⟨x,hx,hf'⟩
    · exact zone_part hB ((isClosedIn_of_mem_comps (d.piece_sub hB)).2 e old
        (Finset.not_disjoint_iff.mpr ⟨_,hye,mem_verts_of_mem hfB hyf⟩))
    obtain ⟨hfH,hxf⟩ := spokes_iff.mp hf'
    exact zone_part (fan_piece hx (fan_iff.mpr ⟨hC,f,hfH,hxf,
      Finset.not_disjoint_iff.mpr ⟨_,hyf,mem_verts_of_mem heC hye⟩⟩)) heC
  exact zone_spoke hx (spokes_iff.mpr ⟨del_subset _ _ he,hxe⟩)

theorem zone_mem (hs : S ⊆ I) : zone H I P S ∈ comps (del H (I \ S)) := by
  let R := del H (I \ S)
  have a : InA R := d.a.ha.mono (del_subset _ _)
  have sub : P ⊆ R := zone_start.trans (d.zone_sub hs)
  obtain ⟨e,he⟩ := d.pconn.1
  obtain ⟨p,hpe⟩ := d.padm.ha.edges_nonempty e he
  have hp := mem_verts_of_mem he hpe
  have hpR := verts_mono sub hp
  let K := compOf R p
  have km : K ∈ comps R := mem_comps.mpr ⟨p,hpR,rfl⟩
  have cl := isClosedIn_of_mem_comps km
  have hpK : p ∈ verts K := mem_verts_compOf hpR
  have ps := d.pconn.sub_of_closed a sub cl hp hpK
  have sp : ∀ x ∈ S, spokes H x ⊆ K := by
    intro x hx f hf
    obtain ⟨g,hg,hxg,hn⟩ := d.near _ (hs hx)
    obtain ⟨q,hq,hqP⟩ := Finset.not_disjoint_iff.mp hn
    have gK := cl.2 g (d.star_in hs hx (spokes_iff.mpr ⟨hg,hxg⟩))
      (Finset.not_disjoint_iff.mpr ⟨q,hq,verts_mono ps hqP⟩)
    exact cl.2 f (d.star_in hs hx hf) (Finset.not_disjoint_iff.mpr
      ⟨x,(spokes_iff.mp hf).2,mem_verts_of_mem gK hxg⟩)
  have eq : zone H I P S = K := by
    apply Finset.Subset.antisymm _
      ((connected_component a km).sub_of_closed a cl.1 (d.zone_closed hs)
        hpK (verts_mono zone_start hp))
    intro f hf
    rcases zone_iff.mp hf with ⟨C,hC,hfC⟩|⟨x,hx,hf'⟩
    · have cc := connected_component d.residual.ha (d.piece_sub hC)
      have subC := (zone_part hC).trans (d.zone_sub hs)
      rcases pieces_iff.mp hC with rfl|⟨x,hx,hxC⟩
      · exact ps hfC
      obtain ⟨_,_,g,hg,hxg,hgC⟩ := sat_iff.mp hxC
      obtain ⟨q,hq,hqC⟩ := Finset.not_disjoint_iff.mp hgC
      have hqK := mem_verts_of_mem (sp _ hx (spokes_iff.mpr ⟨hg,hxg⟩)) hq
      exact cc.sub_of_closed a subC cl hqC hqK hfC
    exact sp _ hx hf'
  rw [eq]
  exact km

theorem zone_comps (hs : S ⊆ I) :
    comps (del (zone H I P S) S) = pieces H I P S := by
  have eq : del (zone H I P S) S = (pieces H I P S).biUnion id := by
    ext e
    constructor
    · intro he
      obtain ⟨he',hd⟩ := Finset.mem_filter.mp he
      rcases zone_iff.mp he' with he''|⟨x,hx,h⟩
      · exact Finset.mem_biUnion.mpr he''
      exact (Finset.disjoint_left.mp hd (spokes_iff.mp h).2 hx).elim
    · intro he
      obtain ⟨C,hC,h⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_filter.mpr ⟨zone_part hC h,
        (Finset.mem_filter.mp (d.piece_old hC h)).2.mono_right hs⟩
  rw [eq]
  exact comps_merged d.residual.ha d.piece_sub

theorem zone_adm (hs : S ⊆ I) : Admissible (zone H I P S) :=
  d.a.sub ((d.zone_sub hs).trans (del_subset H _))

theorem zone_conn (hs : S ⊆ I) : Connected (zone H I P S) :=
  connected_component (d.a.ha.mono (del_subset _ _)) (d.zone_mem hs)

theorem zone_high (hs : S ⊆ I) : HighSet (zone H I P S) S := by
  have hi := d.high_partial hs
  refine ⟨?_,fun e he => hi.2 _ (d.zone_sub hs he)⟩
  intro x hx
  obtain ⟨e,he,hxe,_⟩ := d.near x (hs hx)
  exact (component_deg (d.zone_mem hs)
    (mem_verts_of_mem (zone_spoke hx (spokes_iff.mpr ⟨he,hxe⟩)) hxe)).trans (hi.1 x hx)

theorem zone_small (hs : S ⊆ I) : slack (zone H I P S) ≤ 1 := by
  have a := d.a.sub (del_subset H (I \ S))
  have b := (deletion d.a.ha d.a.hs d.b.le
    (d.hi.sub (show I \ S ⊆ I from Finset.sdiff_subset))).2.2.2.1.trans d.b
  exact (component_slack a (d.zone_mem hs)).trans b.le

theorem zone_numbers (hs : S ⊆ I) :
    slack (zone H I P S) = 1 ∧
    (verts (zone H I P S)).card = (∑ C ∈ pieces H I P S, (verts C).card) + S.card ∧
    (zone H I P S).card = (∑ C ∈ pieces H I P S, C.card) + 4*S.card ∧
    tau (zone H I P S) = (∑ C ∈ pieces H I P S, tau C) + S.card := by
  have a := d.zone_adm hs
  obtain ⟨hn,hm,ht,hb,_⟩ := deletion a.ha a.hs (d.zone_small hs) (d.zone_high hs)
  have af := a.sub (del_subset _ S)
  have bp : P ∈ comps (del (zone H I P S) S) := by rw [d.zone_comps hs]; exact Finset.mem_insert_self _ _
  have h := component_slack af bp
  rw [d.bp,hb] at h
  rw [← sum_card_verts_comps af.ha.edges_nonempty,d.zone_comps hs] at hn
  rw [← sum_card_comps af.ha.edges_nonempty,d.zone_comps hs] at hm
  rw [tau_eq_sum_comps af.ha.edges_nonempty,d.zone_comps hs] at ht
  exact ⟨le_antisymm (d.zone_small hs) h,hn.symm,hm.symm,ht.symm⟩
end Stage
#print axioms Stage.zone_mem
#print axioms Stage.zone_numbers
end PA757.Review
