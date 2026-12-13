import FourPairs
/- The degree-two centre. Point-plus-pair already forces adjacency of the partners.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem MediumBase.nonadj (h : MediumBase H M) (he : Prior M) (i : LocalInput)
    (dx : deg H x = 2) (dy : deg H y = 2) (ip : Incomp H x y) (no : ¬ Share H x y) :
    Vector H 32 25 13 ∧ 98 ≤ val H := by
  have m := h.m
  have v := h.v
  have a := h.a
  have c := h.c
  have hx := mem_verts_of_deg_pos (show 0 < deg H x by omega)
  have hy := mem_verts_of_deg_pos (show 0 < deg H y by omega)
  obtain ⟨iso,ne,drop,gone,sz,price⟩ := he.pair_data a c (by omega) (by omega) hx hy ip (by omega)
  have hd : (verts H \ verts (del H {x,y})).card ≤ 2 := by
    rw [removed_count (pair_subset hx hy),Finset.card_pair ne,iso]
  have sp := del_ssubset (pair_subset hx hy) (by simp)
  have av := he.all_free a c (by omega) (by omega) _ hx
  have lost : (H \ del H {x,y}).card = 4 := by
    have hh : ¬ (adjGraph H).Adj x y := by
      intro hz
      obtain ⟨_,e,he,hx,hy⟩ := adj_iff_incident.mp hz
      exact no ⟨e,he,hx,hy⟩
    rw [pair_loss_nonadj hh ne,dx,dy]
  have hm := Finset.card_sdiff_add_card_eq_card sp.1
  have w := loss_marks (b:=0) a.inA hx hy ne iso
  simp only [Pi.zero_apply,zero_add,wz] at w
  obtain ⟨⟨n,e,t⟩,cost0⟩ := four_pairs a.inA c he i sp.1 hd lost
    (fun _ h => le_antisymm (linkDemands_of_del_size a.inA h) (nonadj_links a.inA no iso h))
    (a.mono sp.1) (c.remark sp) (by omega) (by omega) (by omega)
    ((low_zero H).remarkable a sp.1) (linkDemands_marks 0)
    (av.not_meet_links a.inA (del_pair_subset H x y))
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

theorem Regular.share (h : Regular H M) (he : Prior M) (i : LocalInput)
    (dx : deg H x = 2) (dy : deg H y = 2) (ip : Incomp H x y) : Share H x y :=
  by_contra fun no => h.clean (.inr (.inr (h.toMediumBase.nonadj he i dx dy ip no)))

theorem MediumBase.partner (h : MediumBase H M) (he : Prior M)
    (dx : deg H x = 2) (sh : Share H x y) (ip : Incomp H x y)
    (hf : f ∈ H) (xf : x ∉ f) (yf : y ∈ f) (zf : z ∈ f) (zy : z ≠ y)
    (dz : deg (del H {x}) z = 1) : False := by
  have m := h.m
  have v := h.v
  have a := h.a
  have c := h.c
  have av := he.all_free a c (by omega) (by omega) _ sh.mem
  have nn := av.forces_absence a.inA ip
  have ht : f ∈ del H {x} := Finset.mem_filter.mpr ⟨hf,by simpa using xf⟩
  have yt := mem_verts_of_mem ht yf
  have h1 := cost_one a.inA sh.mem 0
  simp only [Pi.zero_apply,Nat.cast_zero] at h1
  have tt := (tau_del_bounds a.inA {x}).2
  rw [Finset.card_singleton] at tt
  have sp := del_strict sh.mem
  have at' := a.mono sp.1
  have st := c.remark sp
  obtain ⟨e,he',xe,ye⟩ := sh
  have by' := lost_mark he' xe ye yt
  have h2 := cost_bad at'.inA yt nn (remark H (del H {x}) 0)
  dsimp only at h2
  have pos := Finset.card_pos.mpr (show (isolates (del H {x}) {y}).Nonempty from
    ⟨z,leaf_isolated dz ht zf yf zy⟩)
  have sub := del_subset (del H {x}) {y}
  have := Finset.card_le_card sp.1
  have := Finset.card_le_card sub
  have := he.nonneg (at'.mono sub) (st.remark sub) (by omega)
  have := one_le_deg yt
  unfold val at v
  omega

theorem Regular.one_partner (h : Regular H M) (he : Prior M) (i : LocalInput)
    (dx : deg H x = 2) (hy : y ∈ verts H) (hz : z ∈ verts H)
    (dy : deg H y ≤ 2) (dz : deg H z ≤ 2)
    (iy : Incomp H x y) (iz : Incomp H x z) : y = z := by
  have a := h.a
  have c := h.c
  have m := h.m
  have v := h.v
  have hx := mem_verts_of_deg_pos (show 0 < deg H x by omega)
  have nx := h.avail he x hx
  have xy := nx.ne_of_incomp iy
  have xz := nx.ne_of_incomp iz
  have many : H.card ≠ 1 := by
    have := Finset.card_filter_le H (x ∈ ·)
    unfold deg at dx
    omega
  by_contra ne
  obtain ⟨f,hf,yf,zf⟩ := h.adjacent he i hx hy hz dx.le dy dz ne iy iz
  have xf : x ∉ f := by
    intro xf
    have edge : ({x,y,z}:link) ∈ H := by
      rw [tri_eq_of_subset (a.inA.1.card3 _ hf) xf yf zf xy xz ne];exact hf
    have := (he.light i.atom (M+1)).leaf_common he a c (by omega) (by omega) (by omega)
      many edge dx.le iy iz
    omega
  have leaf : ∀ t ∈ f, deg H t ≤ 2 → Incomp H x t → deg (del H {x}) t = 1 := by
    intro t tf dt ip
    have ht : f ∈ del H {x} := Finset.mem_filter.mpr ⟨hf,by simpa using xf⟩
    have := one_le_deg (mem_verts_of_mem ht tf)
    have := deg_mono (del_subset H {x}) t
    by_cases d : deg H t = 2
    · obtain ⟨e,he',xe,te⟩ := h.share he i dx d ip
      have := Cross.incident_deg a.inA he' xe te (nx.ne_of_incomp ip)
      omega
    omega
  by_cases d : deg H y = 2
  · exact h.toMediumBase.partner he dx (h.share he i dx d iy) iy hf xf yf zf
      (Ne.symm ne) (leaf _ zf dz iz)
  by_cases d' : deg H z = 2
  · exact h.toMediumBase.partner he dx (h.share he i dx d' iz) iz hf xf zf yf
      ne (leaf _ yf dy iy)
  have := one_le_deg hy
  have := one_le_deg hz
  apply many
  rw [c.double_leaf a.inA hf yf zf ne (by omega) (by omega),Finset.card_singleton]

#print axioms Regular.one_partner
end PA757.Review.Psi
