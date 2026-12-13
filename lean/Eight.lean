import Merge
/- Clean leaves at eight and in one-centre restorations.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H F P D C : sys} {x y : ℝ} {e f : link}

theorem clean_support_sum (a : Admissible H) (hx : x ∈ clean H) (he : e ∈ H)
    (hxe : x ∈ e) : ∑ z ∈ e, deg H z = 5 := by
  classical
  have cl := (Finset.mem_filter.mp hx).2
  have hc := Finset.sum_erase_add e (deg H) hxe
  have hn : ∀ z ∈ e.erase x, deg H z = 2 := by
    intro z hz
    obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
    exact cl.2 z (adj_iff_incident.mpr ⟨hne.symm,e,he,hxe,hz⟩)
  rw [Finset.sum_congr rfl hn,Finset.sum_const,smul_eq_mul,cl.1,
      Finset.card_erase_of_mem hxe,a.ha.1.card3 _ he] at hc
  omega

theorem eight_edges (a : Admissible H) (c : Connected H) (b : slack H = 1)
    (n : (verts H).card = 8) : H.card = 5 := by
  have := sparse_count a.ha a.hs c.1
  unfold slack at b
  omega

theorem eight_clean (a : Admissible H) (c : Connected H) (b : slack H = 1)
    (n : (verts H).card = 8) : (clean H).card ≤ 1 := by
  classical
  have m := eight_edges a c b n
  by_contra! h
  obtain ⟨x,hx,y,hy,nxy⟩ := Finset.one_lt_card.mp h
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (Finset.mem_filter.mp hx).1
  obtain ⟨f,hf,hyf⟩ := in_verts_iff.mp (Finset.mem_filter.mp hy).1
  have hd := supports_disjoint a c b.le (by omega) he hf hxe hyf
    (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 nxy
  have hc : (e ∪ f).card = 6 := by
    rw [Finset.card_union_of_disjoint hd,a.ha.1.card3 _ he,a.ha.1.card3 _ hf]
  have hs := Finset.union_subset (edge_subset_verts he) (edge_subset_verts hf)
  have hh := Finset.card_sdiff_add_card_eq_card hs
  obtain ⟨p,q,npq,eq⟩ := Finset.card_eq_two.mp
    (show (verts H \ (e ∪ f)).card = 2 by omega)
  have sum := Finset.sum_sdiff hs (f := deg H)
  rw [eq,Finset.sum_pair npq,Finset.sum_union hd,clean_support_sum a hx he hxe,
    clean_support_sum a hy hf hyf,sum_deg_eq a.ha.1] at sum
  have dis : Disjoint (e ∪ f) {p,q} := by rw [← eq]; exact Finset.disjoint_sdiff
  have ne : e ≠ f := fun eq => Finset.disjoint_left.mp hd hxe (eq ▸ hxe)
  have sub : ({e,f} : sys) ⊆ del H {p,q} := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_filter.mpr ⟨he,dis.mono_left Finset.subset_union_left⟩,
      Finset.mem_filter.mpr ⟨hf,dis.mono_left Finset.subset_union_right⟩⟩
  have ht := Finset.card_le_card sub
  rw [Finset.card_pair ne] at ht
  have := Finset.card_sdiff_add_card_eq_card (del_subset H {p,q})
  have := pair_loss_le a.ha npq
  omega

noncomputable def kept (H C : sys) := clean H ∩ verts C

theorem kept_leaves (hs : C ⊆ H) : kept H C ⊆ leaves C := by
  classical
  intro x hx
  obtain ⟨h,hv⟩ := Finset.mem_inter.mp hx
  have := (Finset.mem_filter.mp h).2.1
  have := deg_mono hs x
  have := one_le_deg hv
  exact Finset.mem_filter.mpr ⟨hv,by omega⟩

theorem kept_eight (a : Admissible P) (c : Connected P) (b : slack P = 1)
    (n : (verts P).card = 8) (hs : P ⊆ H) : (kept H P).card ≤ 1 := by
  have sub : kept H P ⊆ clean P := fun _ hx =>
    clean_hereditary a c b.le (not_single a.ha b) hs
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
  exact (Finset.card_le_card sub).trans (eight_clean a c b n)

namespace Raised
variable (k : Raised H F D x)
include k

theorem count_kept (d : deg H x = 4) :
    (clean H).card ≤ ∑ C ∈ comps F, (kept H C).card := by
  classical
  have sub : clean H ⊆ (comps F).biUnion (kept H) := by
    intro z hz
    have hv := k.old_leaf d (Finset.mem_filter.mp hz).2.1
    rw [← biUnion_verts_comps k.s.adm.ha] at hv
    obtain ⟨C,hC,hzC⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨C,hC,Finset.mem_inter.mpr ⟨hz,hzC⟩⟩
  exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

theorem kept_off (hc : C ∈ touched F D) : Disjoint (kept H C) (verts D) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz'
  obtain ⟨hz,hzc⟩ := Finset.mem_inter.mp hz
  exact k.leaf_not_touched (verts_mono (port_sub hc) hzc) (Finset.mem_filter.mp hz).2.1 he hze

theorem single_kept (hc : C ∈ touched F D) (n : (verts C).card = 3) :
    (kept H C).card ≤ 1 := by
  obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp (k.s.min_seen hc)
  obtain ⟨he,hCe⟩ := seen_iff.mp he
  obtain ⟨hf,hCf⟩ := seen_iff.mp hf
  obtain ⟨p,hp,hp'⟩ := met_point hCe
  obtain ⟨q,hq,hq'⟩ := met_point hCf
  have neq := k.s.disjoint_points he hf ne hp hq
  have sub : ({p,q} : link) ⊆ verts D := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_verts_of_mem he hp,mem_verts_of_mem hf hq]
  have h : kept H C ∪ {p,q} ⊆ verts C :=
    Finset.union_subset Finset.inter_subset_right (by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hp',hq'])
  have hcard := Finset.card_le_card h
  rw [Finset.card_union_of_disjoint ((k.kept_off hc).mono_right sub),Finset.card_pair neq] at hcard
  omega

theorem tight_kept (sm : SmallInput) (hc : C ∈ touched F D) (b : slack C = 0)
    (t : TightData C) : (kept H C).card ≤ 1 ∧
      ((verts C).card ≠ 3 → (verts C).card ≠ 10 → (kept H C).card = 0) := by
  have hs := kept_leaves ((port_sub hc).trans k.sub)
  have h : (verts C).card ≠ 3 → (verts C).card ≠ 10 → (kept H C).card = 0 := by
    intro h3 h10
    by_contra! hn
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    exact h10 ((t.2 ⟨z,(Finset.mem_filter.mp (hs hz)).2⟩).resolve_left h3)
  refine ⟨?_,h⟩
  by_cases h3 : (verts C).card = 3
  · exact k.single_kept hc h3
  by_cases h10 : (verts C).card = 10
  · have hl := (sm C (k.s.adm.sub (port_sub hc)) (connected_component k.s.adm.ha
      (touch_sub hc)) b (Or.inl h10)).2.2.2 h10
    exact (Finset.card_le_card hs).trans hl
  rw [h h3 h10]
  decide

theorem three_kept (sm : SmallInput) (hc : C ∈ touched F D) (b : slack C = 0)
    (t : TightData C) (h3 : (touched F D).card = 3) :
    ((verts C).card = 3 ∧ C.card = 1 ∧ (kept H C).card ≤ 1) ∨
    ((verts C).card = 10 ∧ C.card = 7 ∧ (kept H C).card = 0) := by
  have a := k.s.adm.sub (port_sub hc)
  have c := connected_component k.s.adm.ha (touch_sub hc)
  obtain ⟨p,hp,q,hq,hpd,hqd,hi⟩ := k.s.incompatible_contacts h3 hc
  rcases data_of_leaf a c b t ⟨_,hp,_,hq,hi⟩ with h|h
  · exact Or.inl ⟨h.1,h.2,k.single_kept hc h.1⟩
  right
  refine ⟨h.1,h.2,?_⟩
  have hl := (sm C a c b (Or.inl h.1)).2.2.2 h.1
  obtain ⟨z,hz,hzD⟩ : ∃ z ∈ leaves C, z ∈ verts D := by
    rcases (tight_inc a c b hp hq hi).2 with h|h
    · exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,hpd⟩
    · exact ⟨q,Finset.mem_filter.mpr ⟨hq,h⟩,hqd⟩
  by_contra! hn
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have hw' := kept_leaves ((port_sub hc).trans k.sub) hw
  exact Finset.disjoint_left.mp (k.kept_off hc) hw ((Finset.card_le_one.mp hl z hz w hw') ▸ hzD)
end Raised
#print axioms eight_clean
#print axioms Raised.three_kept
end PA757.Review
