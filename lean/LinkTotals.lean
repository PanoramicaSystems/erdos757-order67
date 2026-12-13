import FiveBoth
/- Exact link counts and the degree-four-sum deletion with a shared edge.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem links_inj (a : InA H) (hd : (verts H \ verts F).card ≤ 2) :
    Set.InjOn (fun e : link => e ∩ verts F) (↑(H \ F) : Set link) := by
  intro e he f hf eq
  change e ∩ verts F = f ∩ verts F at eq
  have eh := (Finset.mem_sdiff.mp he).1
  have fh := (Finset.mem_sdiff.mp hf).1
  by_contra ne
  have eq' : e ∩ verts F ⊆ e ∩ f := Finset.subset_inter Finset.inter_subset_left
    (by rw [eq];exact Finset.inter_subset_left)
  have hle := (Finset.card_le_card eq').trans (a.1.linear e eh f fh ne)
  have l : ∀ g ∈ H, (g ∩ verts F).card ≤ 1 → g \ verts F = verts H \ verts F := by
    intro g hg h
    have := Finset.card_sdiff_add_card_inter g (verts F)
    have := a.1.card3 g hg
    exact Finset.eq_of_subset_of_card_le
      (Finset.sdiff_subset_sdiff (edge_subset_verts hg) (Finset.Subset.refl _)) (by omega)
  have eq2 := (l e eh hle).trans (l f fh (by rwa [← eq])).symm
  apply ne
  calc
    e = (e \ verts F) ∪ (e ∩ verts F) := (Finset.sdiff_union_inter _ _).symm
    _ = f := by rw [eq,eq2,Finset.sdiff_union_inter]

theorem links_count (a : InA H) (hd : (verts H \ verts F).card ≤ 2) :
    (linkDemands H F).card = (H \ F).card := Finset.card_image_of_injOn (links_inj a hd)

theorem links_total (a : InA H) (hd : (verts H \ verts F).card ≤ 2) :
    size (linkDemands H F) = weight F (remark H F 0) := by
  rw [size,linkDemands,Finset.sum_image (links_inj a hd)]
  have h : weight F (remark H F 0) = weight F (deg (H \ F)) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [remark_apply hx,Pi.zero_apply,zero_add]
  rw [h,weight_links]
  exact Finset.sum_congr rfl (fun e _ => by rw [Finset.inter_comm])

theorem five_of_size (h : PairList D) (sm : ∀ e ∈ D, e.card ≤ 2)
    (cnt : D.card = 3) (sz : size D = 5) :
    ∃ z e f, D = FiveList z e f ∧ e.card = 2 ∧ f.card = 2 ∧ e ≠ f := by
  have ex : ∃ e ∈ D, e.card = 1 := by
    by_contra! no
    have hh : 2 * D.card ≤ size D := by
      apply pair_size_lower
      intro e he
      have := no _ he
      have := (h.ne _ he).card_pos
      omega
    omega
  obtain ⟨g,hg,h1⟩ := ex
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp h1
  have ht := Finset.card_erase_add_one hg
  obtain ⟨e,f,ne,eq⟩ := Finset.card_eq_two.mp (show (D.erase {z}).card = 2 by omega)
  have hd : D = FiveList z e f := by rw [FiveList,← eq,Finset.insert_erase hg]
  have he : e ∈ D := by rw [hd];simp [FiveList]
  have hf : f ∈ D := by rw [hd];simp [FiveList]
  have hs : ({z}:link) ∉ ({e,f}:sys) := by rw [← eq];simp
  rw [size,hd,FiveList,Finset.sum_insert hs,Finset.sum_pair ne,Finset.card_singleton] at sz
  have := sm e he
  have := sm f hf
  exact ⟨z,e,f,hd,by omega,by omega,ne⟩

theorem pair_loss_share (a : InA H) (hn : x ≠ y) (sh : Share H x y) :
    (H \ del H {x,y}).card + 1 = deg H x + deg H y := by
  have h := pair_loss_eq H x y
  have l := pair_loss_le a hn
  obtain ⟨e,he,hx,hy⟩ := sh
  have pos : 1 ≤ ((H.filter (x ∈ ·)) ∩ H.filter (y ∈ ·)).card :=
    Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨he,hx⟩,
      Finset.mem_filter.mpr ⟨he,hy⟩⟩⟩
  omega

theorem loss_marks (a : InA H) (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y)
    (iso : (isolates H {x,y}).card = 0) :
    weight (del H {x,y}) (remark H (del H {x,y}) b) + (b x + deg H x + (b y + deg H y)) =
      weight H b + 3*(H \ del H {x,y}).card := by
  have sb := pair_subset hx hy
  have eq : ({x,y}:link) = verts H \ verts (del H {x,y}) :=
    Finset.eq_of_subset_of_card_le (removed_subset sb) (by rw [removed_count sb,iso,add_zero])
  have h := weight_remark_balance a (del_subset H {x,y}) b
  rw [← eq,Finset.sum_pair ne] at h
  exact h

theorem five_from_links (a : Allowed H) (c : CutFree H)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y)
    (sh : Share H x y) (d4 : deg H x + deg H y = 4) (iso : (isolates H {x,y}).card = 0)
    (av : Available H x) :
    ∃ z e f, FiveReq (del H {x,y}) (remark H (del H {x,y}) 0) z e f ∧
      linkDemands H (del H {x,y}) = FiveList z e f := by
  have ld := pair_loss_share a.inA ne sh
  have hd : (verts H \ verts (del H {x,y})).card ≤ 2 := by
    rw [removed_count (pair_subset hx hy),Finset.card_pair ne,iso]
  have hw := loss_marks (b:=0) a.inA hx hy ne iso
  simp only [Pi.zero_apply,zero_add,wz] at hw
  have hs := links_total a.inA hd
  have he := links_count a.inA hd
  obtain ⟨z,e,f,eq,h2,h2',ef⟩ := five_of_size (linkDemands_pairList a.inA hd)
    (fun _ h => linkDemands_of_del_size a.inA h) (by omega) (by omega)
  have sub := del_ssubset (pair_subset hx hy) (by simp)
  exact ⟨z,e,f,⟨a.mono sub.1,c.remark sub,(low_zero H).remarkable a sub.1,by omega,h2,h2',ef,
    eq ▸ linkDemands_marks 0,eq ▸ linkDemands_freePairs a.inA sub.1,
    eq ▸ av.not_meet_links a.inA (del_pair_subset H x y)⟩,eq⟩

#print axioms five_from_links
end PA757.Review.Psi
