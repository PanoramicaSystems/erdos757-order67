module

public import ArrowAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 5. Identifying incompatible leaves on disjoint supports. The old
minimum cannot decrease. The absence of cuts follows by lifting partitions.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F : System α}
    {u v p q r s z : α} {e : Finset α} {M : ℕ}

/-- If every point on two edges is retained on those edges, a new separation
would lift to an old one. -/
theorem CutFree.map_edges (hc : CutFree H) (f : Finset α → Finset α)
    (hr : ∀ e ∈ H, ∀ t ∈ e, 2 ≤ deg H t → t ∈ f e) :
    CutFree (H.image f) := by
  refine ⟨hc.1.image _, ?_⟩
  intro A B ha hb hd hu
  let P := fun C : System α => H.filter (fun e => f e ∈ C)
  have hpos : ∀ C : System α, C ⊆ H.image f → C.Nonempty → (P C).Nonempty := by
    rintro C hs ⟨e,he⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp (hs he)
    exact ⟨d,Finset.mem_filter.mpr ⟨hd,he⟩⟩
  have hA := hpos A (hu ▸ Finset.subset_union_left) ha
  have hB := hpos B (hu ▸ Finset.subset_union_right) hb
  have hd' : Disjoint (P A) (P B) :=
    Finset.disjoint_left.mpr fun _ h k =>
      Finset.disjoint_left.mp hd (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2
  have hu' : P A ∪ P B = H := by
    apply Finset.Subset.antisymm (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro d h
    have h' : f d ∈ A ∪ B := by rw [hu]; exact Finset.mem_image_of_mem _ h
    rcases Finset.mem_union.mp h' with h'|h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,h'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,h'⟩)
  apply le_trans (hc.2 _ _ hA hB hd' hu')
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_inter.mp ht
  obtain ⟨d,hd₁,htd⟩ := in_verts_iff.mp ht₁
  obtain ⟨g,hg₁,htg⟩ := in_verts_iff.mp ht₂
  have hne : d ≠ g := fun h => Finset.disjoint_left.mp hd' hd₁ (h.symm ▸ hg₁)
  obtain ⟨hdH,hdA⟩ := Finset.mem_filter.mp hd₁
  obtain ⟨hgH,hgB⟩ := Finset.mem_filter.mp hg₁
  have d2 := two_le_deg hdH hgH htd htg hne
  exact Finset.mem_inter.mpr ⟨mem_verts_of_mem hdA (hr d hdH _ htd d2),
    mem_verts_of_mem hgB (hr g hgH _ htg d2)⟩

namespace Merge

def reroute (v : α) (S e : Finset α) := if v ∈ e then S else e

def system (H : System α) (u v p q r s : α) :=
  insert {r,s,u} (insert {p,q,u} (del H {u,v}))

structure Data (H : System α) (u v p q r s : α) : Prop where
  allowed : Allowed H
  free : CutFree H
  du : deg H u = 1
  dv : deg H v = 1
  left : ({u,p,q} : Finset α) ∈ H
  right : ({v,r,s} : Finset α) ∈ H
  disj : Disjoint ({u,p,q} : Finset α) {v,r,s}
  incomp : Incomp H u v

variable (h : Data H u v p q r s)

namespace Data

theorem only_left (h : Data H u v p q r s) :
    ∀ e ∈ H, u ∈ e → e = {u,p,q} :=
  fun _ he hu => leaf_only h.du h.left (by simp) he hu

theorem only_right (h : Data H u v p q r s) :
    ∀ e ∈ H, v ∈ e → e = {v,r,s} :=
  fun _ he hv => leaf_only h.dv h.right (by simp) he hv

theorem image (h : Data H u v p q r s) :
    H.image (reroute v {r,s,u}) = system H u v p q r s := by
  have hv : v ∉ ({u,p,q} : Finset α) := Finset.disjoint_right.mp h.disj (by simp)
  have hp : ({u,p,q} : Finset α) = {p,q,u} := by ext; simp; tauto
  ext e
  rw [system,Finset.mem_insert,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro ⟨d,hd,rfl⟩
    by_cases h₁ : v ∈ d
    · exact Or.inl (ite_eq_left h₁)
    rw [reroute,ite_eq_right h₁]
    by_cases h₂ : u ∈ d
    · exact Or.inr (Or.inl ((h.only_left d hd h₂).trans hp))
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hd,by simp [h₁,h₂]⟩))
  · rintro (rfl|rfl|hd)
    · exact ⟨_,h.right,ite_eq_left (by simp)⟩
    · exact ⟨_,h.left,(ite_eq_right hv).trans hp⟩
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
    exact ⟨_,hd,ite_eq_right (Finset.disjoint_right.mp hd' (by simp))⟩

theorem cut (h : Data H u v p q r s) : CutFree (system H u v p q r s) := by
  rw [← h.image]
  apply h.free.map_edges
  intro e he z hz dz
  rw [reroute]
  split
  next hv =>
    have nz : z ≠ v := by have := h.dv; intro hh; rw [hh] at dz; omega
    rw [h.only_right e he hv] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton,nz,false_or] at hz ⊢
    tauto
  next => exact hz

theorem deg_low (_h : Data H u v p q r s) : deg (system H u v p q r s) u ≤ 2 := by
  have hi : ((system H u v p q r s).filter (u ∈ ·)) ⊆
      ({{r,s,u},{p,q,u}} : System α) := by
    intro e he
    obtain ⟨he,hue⟩ := Finset.mem_filter.mp he
    rcases Finset.mem_insert.mp he with rfl|he
    · simp
    rcases Finset.mem_insert.mp he with rfl|he
    · simp
    exact (Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hue (by simp)).elim
  have hc := Finset.card_insert_le ({r,s,u} : Finset α) ({{p,q,u}} : System α)
  rw [Finset.card_singleton] at hc
  exact (Finset.card_le_card hi).trans hc

theorem subcubic (h : Data H u v p q r s) : Subcubic (system H u v p q r s) := by
  intro z
  by_cases hzu : z = u
  · rw [hzu]
    exact h.deg_low.trans (by decide)
  rw [← h.image]
  let f := reroute v {r,s,u}
  have ha : ((H.image f).filter (z ∈ ·)) ⊆ (H.filter (z ∈ ·)).image f := by
    intro e he
    obtain ⟨he,hze⟩ := Finset.mem_filter.mp he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,?_⟩,rfl⟩
    unfold f reroute at hze
    split at hze
    next hv =>
      rw [h.only_right d hd hv]
      simp only [Finset.mem_insert,Finset.mem_singleton,hzu,or_false] at hze ⊢
      tauto
    next => exact hze
  exact ((Finset.card_le_card ha).trans Finset.card_image_le).trans (h.allowed.subcubic z)

theorem regular (h : Data H u v p q r s) : IsL3 (system H u v p q r s) := by
  have ha := h.allowed.inA
  obtain ⟨up,uq,pq⟩ := triple_ne ha.1 h.left
  have rs := (triple_ne ha.1 h.right).2.2
  have d₁ := Finset.disjoint_left.mp h.disj (show u ∈ ({u,p,q} : Finset α) by simp)
  have d₂ := Finset.disjoint_left.mp h.disj (show p ∈ ({u,p,q} : Finset α) by simp)
  have d₃ := Finset.disjoint_left.mp h.disj (show q ∈ ({u,p,q} : Finset α) by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at d₁ d₂ d₃
  have hs := del_subset H {u,v}
  apply join_isL3' (ha.mono hs).1 _ pq rs up.symm uq.symm
    (Ne.symm d₁.2.1) (Ne.symm d₁.2.2) d₂.2.1 d₂.2.2 d₃.2.1 d₃.2.2
  · rintro e he ⟨hp,hq⟩
    have heq := eq_of_two_common ha.1 (hs he) h.left pq hp hq (by simp) (by simp)
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2
      (show u ∈ e by rw [heq]; simp) (by simp)
  · rintro e he ⟨hr,hs'⟩
    have heq := eq_of_two_common ha.1 (hs he) h.right rs hr hs' (by simp) (by simp)
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2
      (show v ∈ e by rw [heq]; simp) (by simp)
  · intro e he
    exact Finset.disjoint_right.mp (Finset.mem_filter.mp he).2 (by simp)

theorem creates (h : Data H u v p q r s) (he : Earlier α M) (hm : H.card < M)
    (hu : U H ≤ 5) : ¬ F7Free (system H u v p q r s) := by
  intro hfree
  have ha' : InA (system H u v p q r s) := ⟨h.regular,hfree⟩
  have hn : Noncubic (system H u v p q r s) :=
    ⟨u,mem_verts_of_mem (show ({r,s,u} : Finset α) ∈ system H u v p q r s
      from Finset.mem_insert_self _ _) (by simp),h.deg_low.trans_lt (by decide)⟩
  have ha := Allowed.of_connected ha' h.subcubic hn h.cut.connected
  have hm' : (system H u v p q r s).card ≤ H.card := ident_card h.left h.right h.disj
  have hv : (verts (system H u v p q r s)).card + 1 ≤ (verts H).card :=
    ident_verts h.allowed.inA.1 h.left h.right h.disj
  have ht : tau H ≤ tau (system H u v p q r s) :=
    ident_tau h.allowed.inA.edges_nonempty h.only_left h.only_right h.incomp
  have he' := he _ ha h.cut (hm'.trans_lt hm)
  rw [U,h.cut.ncomp_eq_one ha'] at he'
  rw [U,h.free.ncomp_eq_one h.allowed.inA] at hu
  omega

theorem directs (h : Data H u v p q r s) (he : Earlier α M) (hm : H.card < M)
    (hu : U H ≤ 5) : Arrow H u v ∨ Arrow H v u := by
  have hs := del_subset H {u,v}
  have hnu : u ∉ verts (del H {u,v}) :=
    Finset.disjoint_right.mp (disjoint_verts_del H {u,v}) (by simp)
  rcases gadget_cases (h.allowed.inA.mono hs).2 hnu (h.creates he hm hu) with ha|ha
  · obtain ⟨x,b,i,j,hx,hp,hq,hb,-⟩ := ha
    have hx' : ({v,x,b} : Finset α) ∈ H := by
      rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.right
      exact mem_of_perm h.right (fun _ => or_congr Iff.rfl or_comm)
    exact Or.inr ⟨x,b,p,q,i,j,hx',h.left,hs hp,hs hq,hs hb⟩
  obtain ⟨x,b,i,j,hx,hr,hs',hb,-⟩ := ha
  have hx' : ({u,x,b} : Finset α) ∈ H := by
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.left
    exact mem_of_perm h.left (fun _ => or_congr Iff.rfl or_comm)
  exact Or.inl ⟨x,b,r,s,i,j,hx',h.right,hs hr,hs hs',hs hb⟩

end Data

theorem direct (he : Earlier α M) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card < M) (hu : U H ≤ 5)
    (du : deg H u = 1) (dv : deg H v = 1)
    (hs : SepLeaves H u v) (hi : Incomp H u v) : Arrow H u v ∨ Arrow H v u := by
  obtain ⟨e,he',hu'⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (by omega : 0 < deg H u))
  obtain ⟨f,hf,hv'⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (by omega : 0 < deg H v))
  have hd := hs e he' hu' f hf hv'
  obtain ⟨p,q,-,-,-,rfl⟩ := exists_eq_triple (ha.inA.1.card3 e he') hu'
  obtain ⟨r,s,-,-,-,rfl⟩ := exists_eq_triple (ha.inA.1.card3 f hf) hv'
  have data : Data H u v p q r s := ⟨ha,hc,du,dv,he',hf,hd,hi⟩
  exact data.directs he hm hu

end Merge
end PA757
