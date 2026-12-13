import Five
/- Precise deletion estimates when the deleted points cannot be
   simultaneously selected. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C : sys} {b : ℝ → ℕ} {e f X T : link} {x y : ℝ} {M j k : ℕ}

def Narrow (H : sys) (X : link) (k : ℕ) :=
  ∀ T, Pack H T → (T ∩ X).card ≤ k

theorem Narrow.one (h : ∀ p ∈ X, ∀ q ∈ X, ∃ z, Share H p z ∧ Share H q z) :
    Narrow H X 1 := by
  intro T ht
  rw [Finset.card_le_one]
  intro p hp q hq
  obtain ⟨pt,px⟩ := Finset.mem_inter.mp hp
  obtain ⟨qt,qx⟩ := Finset.mem_inter.mp hq
  obtain ⟨z,a,b⟩ := h p px q qx
  exact ht.apart _ pt _ qt z a b

theorem Narrow.edge (he : e ∈ H) (hs : X ⊆ e) : Narrow H X 1 :=
  .one (fun p hp _ hq => ⟨p,⟨e,he,hs hp,hs hp⟩,⟨e,he,hs hq,hs hp⟩⟩)

theorem Narrow.pair (h : Share H x y) : Narrow H {x,y} 1 := by
  obtain ⟨e,he,hx,hy⟩ := h
  exact .edge he (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩)

theorem Narrow.cubic (dx : deg H x = 3) : Narrow H {x} 0 := by
  intro T ht
  have hn : x ∉ T := fun h => by have := (ht.yes x h).low; omega
  simp [hn]

theorem Narrow.loss (h : Narrow H X k) : J H ≤ J (del H X) + k + (isolates H X).card := by
  obtain ⟨T,ht,eq⟩ := best H
  have sub : T \ verts (del H X) ⊆ (T ∩ X) ∪ isolates H X := by
    intro x hx
    obtain ⟨hT,hn⟩ := Finset.mem_sdiff.mp hx
    by_cases hh : x ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hT,hh⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨ht.sub hT,hn⟩,hh⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := h _ ht
  have := pack_loss ht (del_subset H X)
  omega

theorem Narrow.cost_bound (h : Narrow H X k) (a : InA H) (hx : X ⊆ verts H) (b : ℝ → ℕ) :
    let F := del H X
    cost F (remark H F b) ≤ cost H b - 162*(X.card : ℤ) + 2*k -
      205*(isolates H X).card - 45*(∑ x ∈ X, (b x + deg H x) : ℕ) +
        657*((tau H : ℤ) - tau F) := by
  have := h.loss
  have := weight_del_le a hx b
  have := card_verts_eq_del hx
  have := Finset.card_sdiff_add_card_eq_card (del_subset H X)
  dsimp only
  unfold cost
  omega

theorem Narrow.incomp (h : Narrow H {x,y} k) (a : InA H) (hx : x ∈ verts H)
    (hy : y ∈ verts H) (hn : x ≠ y) (ip : Incomp H x y) :
    cost (del H {x,y}) (remark H (del H {x,y}) 0) ≤
      val H + 243 + 2*k - 205*(isolates H {x,y}).card - 45*((deg H x : ℤ) + deg H y) := by
  have sb := Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have hh := h.cost_bound a sb 0
  simp only [Finset.card_pair hn,Finset.sum_pair hn,Pi.zero_apply,zero_add,Nat.cast_add] at hh
  have := incomp_del_le a hn ip
  unfold val
  omega

theorem value_single (he : e.card = 3) : val {e} = 52 := by
  have hw := Narrow.edge (Finset.mem_singleton_self e) (Finset.Subset.refl e)
  have v : verts ({e} : sys) = e := verts_singleton e
  obtain ⟨T,ht,eq⟩ := best {e}
  have hl := hw T ht
  rw [← v,Finset.inter_eq_left.mpr ht.sub] at hl
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hd : deg ({e} : sys) x = 1 := by simp [deg,Finset.filter_singleton,hx]
  have := (Eligible.leaf hd).one
  rw [val_eq,v,he,tau_singleton he,Finset.card_singleton]
  omega

theorem low_zero (H : sys) : LowMarks H 0 := by simp [LowMarks]

theorem LowMarks.remarkable (l : LowMarks H b) (a : Allowed H) (s : F ⊆ H) :
    LowMarks F (remark H F b) := by
  intro x hx h
  rw [remark_apply hx] at h
  have := deg_split s x
  by_cases hb : 0 < b x
  · have := l _ (verts_mono s hx) hb
    omega
  have := a.subcubic x
  omega

theorem nonadj_links (a : InA H) (nx : ¬ Share H x y) (iso : (isolates H {x,y}).card = 0)
    (he : e ∈ linkDemands H (del H {x,y})) : 2 ≤ e.card := by
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp he
  have h := (Finset.mem_sdiff.mp hf).1
  have no : ∀ z ∈ f \ verts (del H {x,y}), z ∈ ({x,y} : link) := by
    intro z hz
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hz
    by_contra hh
    have h1 : z ∈ isolates H {x,y} := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨mem_verts_of_mem h hv,hn⟩,hh⟩
    have := Finset.card_pos.mpr (show (isolates H {x,y}).Nonempty from ⟨z,h1⟩)
    omega
  have hl : (f \ verts (del H {x,y})).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro v hv w hw
    have vv := (Finset.mem_sdiff.mp hv).1
    have ww := (Finset.mem_sdiff.mp hw).1
    have hv' := no v hv
    have hw' := no w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv' hw'
    rcases hv' with rfl|rfl <;> rcases hw' with rfl|rfl
    · rfl
    · exact (nx ⟨f,h,vv,ww⟩).elim
    · exact (nx ⟨f,h,ww,vv⟩).elim
    · rfl
  have := Finset.card_sdiff_add_card_inter f (verts (del H {x,y}))
  have := a.1.card3 _ h
  omega

#print axioms Narrow.incomp
end PA757.Review.Psi
