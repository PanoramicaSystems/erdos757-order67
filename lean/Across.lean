import SecondDrop
/- Some two-point link must cross the two components.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem Tip.bridge (h : Tip H K R M v a b) (ab : Sides R A B) :
    ∃ g ∈ linkDemands K R, ∃ x ∈ g, x ∈ verts A ∧ ∃ y ∈ g, y ∈ verts B := by
  let L := K.filter fun e => ∃ x ∈ e, x ∈ verts A
  have sub : L ⊆ K := Finset.filter_subset _ _
  have ny : ∀ e ∈ K \ L, ∀ y ∈ e, y ∉ verts A := by
    intro e he y hy ya
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp he).1,y,hy,ya⟩)
  have left : L.Nonempty := by
    obtain ⟨e,he⟩ := nonempty_of_mem_comps ab.ha
    obtain ⟨x,hx⟩ := ab.a.edges_nonempty _ (ab.sub he)
    exact ⟨e,Finset.mem_filter.mpr ⟨h.subR (ab.sub he),x,hx,mem_verts_of_mem he hx⟩⟩
  have right : (K \ L).Nonempty := by
    obtain ⟨e,he⟩ := nonempty_of_mem_comps ab.hb
    refine ⟨e,Finset.mem_sdiff.mpr ⟨h.subR (ab.rev.sub he),?_⟩⟩
    intro hh
    obtain ⟨x,hx,xa⟩ := (Finset.mem_filter.mp hh).2
    exact Finset.disjoint_left.mp ab.dis xa (mem_verts_of_mem he hx)
  have dis : Disjoint L (K \ L) := Finset.disjoint_left.mpr
    fun _ he hf => (Finset.mem_sdiff.mp hf).2 he
  have len := h.cf.2 _ _ left right dis (Finset.union_sdiff_of_subset sub)
  obtain ⟨y,hy,ya⟩ := Finset.exists_mem_ne len a
  obtain ⟨e,he,ye⟩ := in_verts_iff.mp (Finset.mem_inter.mp hy).1
  obtain ⟨f,hf,yf⟩ := in_verts_iff.mp (Finset.mem_inter.mp hy).2
  have yv : y ≠ v := by
    intro eq
    subst y
    exact (Finset.mem_sdiff.mp hf).2 (by
      rw [leaf_only h.dv h.edge (by simp) (Finset.mem_sdiff.mp hf).1 yf,
        ← leaf_only h.dv h.edge (by simp) (sub he) ye];exact he)
  have yr := h.live (mem_verts_of_mem (sub he) ye) ya yv
  have yb := (ab.either yr).resolve_left (ny f hf y yf)
  obtain ⟨x,xe,xa⟩ := (Finset.mem_filter.mp he).2
  have no : e ∉ R := by
    intro er
    rw [← ab.union] at er
    rcases Finset.mem_union.mp er with ee|ee
    · exact Finset.disjoint_left.mp ab.dis (mem_verts_of_mem ee ye) yb
    exact Finset.disjoint_left.mp ab.dis xa (mem_verts_of_mem ee xe)
  exact ⟨_,linkDemands_mem.mpr ⟨e,Finset.mem_sdiff.mpr ⟨sub he,no⟩,rfl⟩,x,
    Finset.mem_inter.mpr ⟨xe,verts_mono ab.sub xa⟩,xa,y,Finset.mem_inter.mpr ⟨ye,yr⟩,yb⟩

theorem Tip.req (h : Tip H K R M v a b) :
    ∃ z e f, FiveReq R (remark K R 0) z e f ∧ linkDemands K R = FiveList z e f := by
  rw [h.pair]
  exact five_from_links h.allowed h.cf h.ha h.hv h.ne h.sh h.d4 h.iso (h.av _ h.ha)

theorem Tip.crosses (h : Tip H K R M v a b) (nt : ¬ Connected R) :
    ∃ A B z e f, FiveSides R A B (remark K R 0) z e f ∧ Spans A B f ∧ linkDemands K R = FiveList z e f := by
  obtain ⟨z,e,f,k,eq⟩ := h.req
  have := h.tr.margin
  have := h.price
  have := h.h.v
  obtain ⟨A,B,w⟩ := k.parts h.h.prior (by omega) (by omega) nt
  obtain ⟨g,hg,x,hx,xa,y,hy,yb⟩ := h.bridge w.sides
  have ne : x ≠ y := fun hh => Finset.disjoint_left.mp w.sides.dis (hh ▸ xa) yb
  have sp : g.card = 2 → Spans A B g := by
    intro sz
    exact ⟨x,xa,y,yb,(Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by rw [sz, Finset.card_pair ne])).symm⟩
  rw [eq] at hg
  simp only [FiveList,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact (ne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  · exact ⟨_,_,_,_,_,w.swap,sp k.he,by rw [eq];unfold FiveList;rw [Finset.pair_comm g f]⟩
  exact ⟨_,_,_,_,_,w,sp k.hf,eq⟩

#print axioms Tip.crosses
end PA757.Review.Psi
