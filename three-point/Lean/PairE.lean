import NonEdge
import CapacityCut
import Route
import LeafPair

/-!
The PAIR-E assertion of Open Problems Lab, aprime/README.md.
We use the link assignment of Lemma 11, replacing the conjectural
classification by the gap and pair properties of tight components,
and resolve the leaf case by the three-unavailable-point bound.
-/
namespace Descent
open Liu757 OpenProblemsLab.HY

theorem pair_e_from (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (p4 : PropFour ℕ) {E : Family ℕ} {x y : ℕ} (q : InQ E)
    (s : 3 * (verts E).card + E.card = 9 * τ E + 1)
    (hx : x ∈ verts E) (hy : y ∈ verts E) (ne : x ≠ y) (nc : ∀ e ∈ E, x ∈ e → y ∉ e) :
    Compatible E x y := by
  by_contra inc
  have dx := leaf_pair bd p4 q s hx hy ne nc inc
  have dy := leaf_pair bd p4 q s hy hx ne.symm
    (fun e he hey hex => nc e he hex hey)
    (fun ⟨T,hT,ty,tx⟩ => inc ⟨T,hT,tx,ty⟩)
  let F := del E {x,y}
  have sub : F ⊆ E := del_subset E {x,y}
  obtain ⟨cost,tight,full,size⟩ := nonedge_delete bd q s hx hy ne nc inc dx dy
  have cap := capacity_cut bd p4 q sub full tight
  have meet : ∀ e ∈ E \ F, (e ∩ verts F).Nonempty := by
    intro e he
    have h := (Finset.mem_sdiff.mp he).1
    by_contra miss
    have small : e ⊆ {x,y} := by
      intro z hz
      by_contra other
      have zF : z ∈ verts F := by
        rw [full]
        exact Finset.mem_sdiff.mpr ⟨subset_verts h hz,other⟩
      exact miss ⟨z,Finset.mem_inter.mpr ⟨hz,zF⟩⟩
    have sz := Finset.card_le_card small
    rw [q.l3.card3 _ h, Finset.card_pair ne] at sz
    omega
  obtain ⟨T,hT,more⟩ := route_four (q.mono sub) tight bd p4 size meet cap
  have ht : IsTransversal E T := by
    intro e he
    by_cases hf : e ∈ F
    · exact hT.1 e hf
    · exact more e (Finset.mem_sdiff.mpr ⟨he,hf⟩)
  have h := (tau_le ht).trans_eq hT.2
  change τ F + 1 = τ E at cost
  omega

end Descent
