module

public import LinkDemands
public import CapacityBridge
public import Deletion

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Leaf supports, lost points and applications of the two-edge construction.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C : System α} {x y z p q : α}
    {e f X : Finset α} {b : α → ℕ} {M L : ℕ}

theorem U_singleton (he : e.card = 3) : U ({e} : System α) = 2 := by
  have hp := phi_singleton he
  unfold phi at hp
  unfold U
  rw [verts_singleton, he, Finset.card_singleton, tau_singleton he] at hp ⊢
  omega

theorem leaf_only (dx : deg H x = 1) (he : e ∈ H) (hx : x ∈ e)
    (hf : f ∈ H) (hxf : x ∈ f) : f = e := by
  by_contra h
  have := two_le_deg hf he hxf hx h
  omega

theorem leaf_incomp (dx : deg H x = 1) (he : e ∈ H) (hx : x ∈ e)
    (hy : y ∈ e) (hne : x ≠ y) : Incomp H x y := by
  exact (incomp_of_pendant hne (fun _ hf hxf => (leaf_only dx he hx hf hxf).symm ▸ hy)).symm

theorem isolated_of_meets (hx : x ∈ verts H) (hn : x ∉ X)
    (hi : ∀ e ∈ H, x ∈ e → (e ∩ X).Nonempty) : x ∈ isolates H X := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,?_⟩, hn⟩
  intro hv
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hv
  obtain ⟨he,hd⟩ := Finset.mem_filter.mp he
  obtain ⟨y,hy⟩ := hi e he hxe
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2

theorem leaf_isolated (dx : deg H x = 1) (he : e ∈ H) (hx : x ∈ e)
    (hy : y ∈ e) (hne : x ≠ y) : x ∈ isolates H {y} := by
  apply isolated_of_meets (mem_verts_of_mem he hx) (by simpa using hne)
  intro f hf hxf
  rw [leaf_only dx he hx hf hxf]
  exact ⟨y,Finset.mem_inter.mpr ⟨hy,by simp⟩⟩

theorem two_edges_isolated (dz : deg H z ≤ 2) (he : e ∈ H) (hf : f ∈ H)
    (hze : z ∈ e) (hzf : z ∈ f) (hef : e ≠ f)
    (hx : x ∈ e) (hy : y ∈ f) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ isolates H {x,y} := by
  apply isolated_of_meets (mem_verts_of_mem he hze) (by simp [hzx,hzy])
  intro g hg hzg
  rcases eq_of_two_of_deg dz he hf hze hzf hef hg hzg with h|h
  · rw [h]
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,by simp⟩⟩
  · rw [h]
    exact ⟨y,Finset.mem_inter.mpr ⟨hy,by simp⟩⟩

/-- In a cut-free system two leaves on one edge force a singleton system. -/
theorem CutFree.double_leaf (hc : CutFree H) (ha : InA H) (he : e ∈ H)
    (hx : x ∈ e) (hy : y ∈ e) (hne : x ≠ y)
    (dx : deg H x = 1) (dy : deg H y = 1) : H = {e} := by
  rcases (H.erase e).eq_empty_or_nonempty with hnil|hpos
  · have h := Finset.insert_erase he
    rw [hnil] at h
    exact h.symm
  have hd : Disjoint ({e} : System α) (H.erase e) := by simp
  have hu : ({e} : System α) ∪ H.erase e = H := by simp [he]
  have hh := hc.2 _ _ (Finset.singleton_nonempty _) hpos hd hu
  rw [verts_singleton] at hh
  have hnot : ∀ a ∈ e, deg H a = 1 → a ∉ verts (H.erase e) := by
    intro a h' d hv
    obtain ⟨f,hf,haf⟩ := in_verts_iff.mp hv
    obtain ⟨hn,hf⟩ := Finset.mem_erase.mp hf
    exact hn (leaf_only d he h' hf haf)
  have hss : e ∩ verts (H.erase e) ⊆ (e.erase x).erase y := by
    intro a h
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp h
    exact Finset.mem_erase.mpr ⟨fun h => hnot y hy dy (h ▸ h₂),
      Finset.mem_erase.mpr ⟨fun h => hnot x hx dx (h ▸ h₂),h₁⟩⟩
  have ht := Finset.card_le_card hss
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hy⟩),
    Finset.card_erase_of_mem hx, ha.1.card3 e he] at ht
  omega

theorem CutFree.nonleaf_corner (hc : CutFree H) (ha : InA H) (hu : U H ≠ 2)
    (he : e ∈ H) (hx : x ∈ e) (hy : y ∈ e) (hne : x ≠ y)
    (dx : deg H x = 1) : 2 ≤ deg H y := by
  have hp := one_le_deg (mem_verts_of_mem he hy)
  by_contra h
  have hh := hc.double_leaf ha he hx hy hne dx (by omega)
  exact hu (hh.symm ▸ U_singleton (ha.1.card3 e he))

theorem Available.ne_of_incomp (hv : Available H x) (hi : Incomp H x y) : x ≠ y := by
  obtain ⟨T,hT,hx⟩ := hv
  exact fun h => hi T hT ⟨hx, h ▸ hx⟩

theorem Available.not_incomp_self (hv : Available H x) : ¬ Incomp H x x :=
  fun hi => hv.ne_of_incomp hi rfl

theorem Low.noMarkedLeaf (hl : Low α M L) (he : Earlier α M) : NoMarkedLeaf α M L := by
  intro H b ha _ hs hm hn hu x
  by_cases hc : CutFree H
  · have h1 := hs.two_le_weight
    rw [Excess_eq] at hu
    exact (hl ha hc hn).noLeaf (by omega) x
  obtain ⟨F,hF⟩ := he.splits_of_cut ha hs hm hc (by omega)
  have hsub : ∀ C ∈ comps F, C ⊂ H := by
    intro C hC
    refine (Finset.ssubset_iff_of_subset (Finset.Subset.trans
      (isClosedIn_of_mem_comps hC).1 hF.sub)).mpr ?_
    obtain ⟨z,hz,_,hnz⟩ := hF.separates hc C hC
    obtain ⟨e,he,hze⟩ := in_verts_iff.mp hz
    exact ⟨e,he,fun heC => hnz (mem_verts_of_mem heC hze)⟩
  have hlt := fun C hC => Finset.card_lt_card (hsub C hC)
  have hb := ha.mono hF.sub
  apply hF.noLeaf_zero (M := M) ha.inA _ _ hu x
  · intro C hC
    exact he C (hb.component hC) (hF.free C hC) ((hlt C hC).trans_le hm)
  · intro C hC
    exact hl (hb.component hC) (hF.free C hC) ((hlt C hC).trans hn)

theorem Low.marked_prescribe_pair [Infinite α] (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : Connected H) (hs : Sufficient H b)
    (hu : Excess H b ≤ 4) (hm : H.card + 2 ≤ M) (hn : H.card + 2 < L)
    (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (bz : 0 < b z) (bp : 0 < b p) (bq : 0 < b q)
    (dz : deg H z ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (hv : Available H z) (hne : p ≠ q) (hnadj : ¬ (adjGraph H).Adj p q) :
    CanMeet H {{z},{p,q}} := by
  apply canMeet_single_pair
  by_contra! h
  exact NoMarkedLeaf.noFork (hl.noMarkedLeaf he) ha hc hs hu hm hn bz bp bq
    ⟨hz,hp,hq,dz,dp,dq,hv.ne_of_incomp h.1,hv.ne_of_incomp h.2,hne,hnadj,h.1,h.2⟩

theorem linkDemands_pairList (ha : InA H) (hd : (verts H \ verts F).card ≤ 2) :
    PairList (linkDemands H F) where
  ne := linkDemands_nonempty ha hd
  unique _ hp _ hq := linkDemands_unique_singleton ha hd hp hq

theorem linkDemands_freePairs (ha : InA H) (hs : F ⊆ H) :
    FreePairs F (linkDemands H F) :=
  fun _ hP _ _ hp _ hq => linkDemands_nonadj ha hs hP hp hq

theorem Low.links_obstruction (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card ≤ M) (hn : H.card ≤ L)
    (hx : Available H x) (hs : F ⊆ del H {x})
    (hD : 3 ≤ (H \ F).card) (hd : (verts H \ verts F).card ≤ 2)
    (hu : Excess F (remark H F 0) ≤ 2) : False := by
  have hf := Finset.Subset.trans hs (del_subset H {x})
  have hh := Finset.card_sdiff_add_card_eq_card hf
  have hlt : F ⊂ H := Finset.ssubset_iff_of_subset hf |>.mpr (by
    obtain ⟨e,h⟩ := Finset.card_pos.mp (show 0 < (H \ F).card by omega)
    exact ⟨e,Finset.mem_sdiff.mp h⟩)
  exact hx.not_meet_links ha.inA hs
    (hl.canMeet_free_pairs he (ha.mono hf) (hc.remark hlt) (by omega) (by omega) hu
      (linkDemands_marks _) (linkDemands_pairList ha.inA hd) (linkDemands_freePairs ha.inA hf))

end PA757
