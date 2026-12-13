module

public import CubicLinks
public import TwoEdge

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Restoring two spokes to a cut-free piece, and meeting one internal
link together with an anchor at a joining edge.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K F C D : System α} {b : α → ℕ}
  {e f j : Finset α} {x y z : α}

theorem CutFree.restore (hc : CutFree C) (he : e.card = 2) (hec : e ⊆ verts C) :
    CutFree (insert (insert x e) C) := by
  by_cases h : insert x e ∈ C
  · simpa only [Finset.insert_eq_of_mem h] using hc
  apply Linked.grow hc h
  exact he.ge.trans (Finset.card_le_card (Finset.subset_inter
    (Finset.subset_insert _ _) hec))

omit [DecidableEq α] in
theorem adjGraph_mono (hs : C ⊆ K) : adjGraph C ≤ adjGraph K := by
  intro x y h
  rcases h with ⟨hne,⟨e,he,hx,hy⟩|⟨e,he,hy,hx⟩⟩
  · exact ⟨hne,Or.inl ⟨e,hs he,hx,hy⟩⟩
  · exact ⟨hne,Or.inr ⟨e,hs he,hy,hx⟩⟩

namespace CubicPorts

theorem restore (h : CubicPorts H K D b x) (hs : C ⊆ K) (hc : CutFree C)
    (hu : U C ≤ 7) (he : e ∈ D) (hf : f ∈ D) (hec : e ⊆ verts C) (hfc : f ⊆ verts C) :
    CanMeet C {e,f} := by
  let G : System α := insert (insert x e) (insert (insert x f) C)
  have hsG : G ⊆ H := Finset.insert_subset (h.old e he)
    (Finset.insert_subset (h.old f hf) (Finset.Subset.trans hs h.sub))
  have hfG : CutFree G := (hc.restore (h.pairs f hf) hfc).restore (h.pairs e he)
    (Finset.Subset.trans hec (verts_mono (Finset.subset_insert _ _)))
  have hcG : G.card ≤ C.card + 2 := by
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ (Finset.card_insert_le _ _)
  have hoG : G.card < H.card := by
    have := Finset.card_le_card hs
    have := h.card
    omega
  have haG := h.minH.proper G ⟨hsG,fun hrev => hoG.not_ge (Finset.card_le_card hrev)⟩
  have hvG : (verts G).card ≤ (verts C).card + 1 := by
    apply le_trans _ (Finset.card_insert_le x (verts C))
    apply Finset.card_le_card
    unfold G
    rw [verts_insert,verts_insert]
    intro y hy
    simp only [Finset.mem_union,Finset.mem_insert] at hy ⊢
    grind
  have haC := h.allowed.mono hs
  have hUG := h.minH.earlier G haG hfG hoG
  have htG : tau G ≤ tau C := by
    unfold U at hUG hu
    rw [hfG.ncomp_eq_one haG.inA] at hUG
    rw [hc.ncomp_eq_one haC.inA] at hu
    omega
  obtain ⟨T,ht,-⟩ := exists_tauSet haG.inA.edges_nonempty
  have hT : IsTransversal C T := fun g hg => ht.1 g
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg))
  have htC : IsTauSet C T := ⟨hT,(ht.2.le.trans htG).antisymm (tau_le_card hT)⟩
  have hxT : x ∉ T := by
    intro hxT
    have hv : IsTransversal C (T.erase x) := by
      intro g hg
      obtain ⟨y,hy⟩ := hT g hg
      obtain ⟨hyg,hyt⟩ := Finset.mem_inter.mp hy
      exact ⟨y,Finset.mem_inter.mpr ⟨hyg,Finset.mem_erase.mpr ⟨fun hyp =>
        h.xnot (verts_mono hs (mem_verts_of_mem hg (hyp ▸ hyg))),hyt⟩⟩⟩
    exact (Finset.card_erase_lt_of_mem hxT).not_ge (htC.2.le.trans (tau_le_card hv))
  refine ⟨T,htC,fun g hg => ?_⟩
  have hgG : insert x g ∈ G := by
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hg]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨y,hy⟩ := ht.1 _ hgG
  obtain ⟨hyg,hyt⟩ := Finset.mem_inter.mp hy
  exact ⟨y,Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hyg).resolve_left
    (fun hyp => hxT (hyp ▸ hyt)),hyt⟩⟩

theorem single [Infinite α] (h : CubicPorts H K D b x) (hs : C ⊆ K) (hc : CutFree C)
    (hu : U C ≤ 2) (he : e ∈ D) (hec : e ⊆ verts C)
    (hzj : z ∈ j) (hz : z ∈ verts C) (dz : deg C z ≤ 2) :
    CanMeet C {j,e} := by
  have ha := h.allowed.mono hs
  have hm : C.card + 2 < H.card := by
    have := h.card
    have := Finset.card_le_card hs
    omega
  have hv := h.minH.earlier.available_of_U ha hc (by omega) (by omega) hz
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp (h.pairs e he)
  have hpe : p ∈ ({p,q} : Finset α) := by simp
  have hqe : q ∈ ({p,q} : Finset α) := by simp
  by_cases hip : Incomp C z p
  · by_cases hiq : Incomp C z q
    · exfalso
      exact h.minH.earlier.noFork ha hc hu hm (z := z) (p := p) (q := q)
        ⟨hz,hec hpe,hec hqe,dz,(deg_mono hs p).trans (h.small he hpe),
        (deg_mono hs q).trans (h.small he hqe),hv.ne_of_incomp hip,hv.ne_of_incomp hiq,hpq,
        fun hadj => h.free _ he (h.pairs _ he) p hpe q hqe (adjGraph_mono hs hadj),hip,hiq⟩
    · exact canMeet_of_compatible hiq hzj hqe
  · exact canMeet_of_compatible hip hzj hpe

end CubicPorts
end PA757
