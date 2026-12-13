import PickCost
/- Five demands after selecting two contacts. Both links cross.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {U V : sys}

structure ContactSplit (H A B : sys) (I : link) (M : ℕ) (x y z : ℝ)
    (U V : sys) (e f : link) : Prop extends Pick H A B I M x y z where
  parts : FiveSides (del B {x,y}) U V (remark B (del B {x,y}) (pins I)) z e f
  one : Spans U V e
  two : Spans U V f
  both : Both (del B {x,y}) U V (remark B (del B {x,y}) (pins I))
  edge : ∃ g ∈ B, x ∈ g ∧ e ⊆ g
  otherEdge : ∃ g ∈ B, y ∈ g ∧ f ⊆ g

theorem Pick.split (r : Pick H A B I M x y z) : ∃ U V e f, ContactSplit H A B I M x y z U V e f := by
  let R := del B {x,y}
  obtain ⟨g,hg,xg⟩ := in_verts_iff.mp r.vx
  obtain ⟨k,hk,yk⟩ := in_verts_iff.mp r.vy
  have gk : g ≠ k := fun h => r.sep ⟨k,hk,h ▸ xg,yk⟩
  have ag : g ∈ B \ R := Finset.mem_sdiff.mpr ⟨hg,fun h =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 xg (by simp)⟩
  have ak : k ∈ B \ R := Finset.mem_sdiff.mpr ⟨hk,fun h =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 yk (by simp)⟩
  have eq : B \ R = {g,k} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨ag,Finset.singleton_subset_iff.mpr ak⟩)
    (by rw [Finset.card_pair gk];exact r.gone.le)).symm
  let e := g ∩ verts R
  let f := k ∩ verts R
  have he : e ∈ linkDemands B R := linkDemands_mem.mpr ⟨g,ag,rfl⟩
  have hf : f ∈ linkDemands B R := linkDemands_mem.mpr ⟨k,ak,rfl⟩
  have hd : (verts B \ verts R).card ≤ 2 := by rw [r.vertices_lost,Finset.card_pair r.ne.1]
  have ne : e ≠ f := fun h => gk (links_inj r.rev.a.inA hd ag ak h)
  have links : linkDemands B R = {e,f} := by simp [linkDemands,eq,e,f]
  have sub : R ⊆ B := del_subset _ _
  have a := r.rev.a
  have u := link_extra_marks B (Finset.singleton_subset_iff.mpr r.survives)
    (show ∀ p ∈ ({z}:link), 0 < pins I p by simpa using r.hz)
  have bad := no_lift_unavailable (O:={z}) r.t (by simpa using r.cold_all r.hz)
  change UsesMarks R (remark B R (pins I)) (insert {z} (linkDemands B R)) at u
  change ¬ CanMeet R (insert {z} (linkDemands B R)) at bad
  rw [links] at u bad
  have req : FiveReq R (remark B R (pins I)) z e f := by
    refine ⟨a.mono sub,r.rev.s.remark sub,r.rev.lm.remarkable a sub,?_,?_,?_,ne,u,?_,bad⟩
    · have h := r.links
      rw [r.gone,r.dxdy.1,r.dxdy.2] at h
      unfold R
      omega
    · exact le_antisymm (linkDemands_of_del_size a.inA he) (nonadj_links a.inA r.sep r.iso he)
    · exact le_antisymm (linkDemands_of_del_size a.inA hf) (nonadj_links a.inA r.sep r.iso hf)
    rw [FiveList,← links]
    intro p hp h2 i hi j hj
    rcases Finset.mem_insert.mp hp with rfl|hp
    · simp at h2
    exact linkDemands_nonadj a.inA sub hp hi hj
  have := r.margins.2
  have := Finset.card_le_card sub
  have pr : cost R (remark B R (pins I)) ≤ 113 := r.price
  obtain ⟨U,V,s,t,h,b⟩ := req.low r.base.prior r.base.light (by omega) (by omega) (by omega)
  exact ⟨U,V,e,f,r,s,t,h,b,⟨g,hg,xg,Finset.inter_subset_left⟩,⟨k,hk,yk,Finset.inter_subset_left⟩⟩
#print axioms Pick.split
end PA757.Review.Psi
