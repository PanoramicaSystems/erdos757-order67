module

public import ColdF7

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Two shared leaves determine a common centre by linearity. Its three
spokes leave no place for another independent leaf.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {x y z p q r w t : α}
    {e : Finset α} {b : α → ℕ} {M L : ℕ}

theorem ColdCore.common_centre (h : ColdCore H b M L) (he : Earlier α M)
    (hLeaf : ∀ x ∈ anchors H b, deg H x = 1)
    (hApart : ∀ x ∈ anchors H b, ∀ y ∈ anchors H b, ¬ (adjGraph H).Adj x y)
    (hsub : e ⊆ anchors H b) (hsize : e.card = 3) :
    ∃ w, ∀ t ∈ e, ∃ f ∈ H, t ∈ f ∧ w ∈ f := by
  obtain ⟨w,x,p,y,q,z,r,hs,rfl,_⟩ := inserted_side h.allowed
    (fun _ hx => hLeaf _ (hsub hx)) (h.side_forced he hLeaf hApart hsub hsize)
  refine ⟨w,?_⟩
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨_,hs.mem₁,by simp,by simp⟩
  · exact ⟨_,hs.mem₂,by simp,by simp⟩
  · exact ⟨_,hs.mem₃,by simp,by simp⟩

theorem ColdCore.spokes (h : ColdCore H b M L) (he : Earlier α M)
    (hLeaf : ∀ x ∈ anchors H b, deg H x = 1)
    (hApart : ∀ x ∈ anchors H b, ∀ y ∈ anchors H b, ¬ (adjGraph H).Adj x y) :
    ∃ w x p y q z r : α, Star3 H w x p y q z r ∧ anchors H b = {x,y,z} ∧
      ({p,q,r} : Finset α) ∈ H := by
  obtain ⟨e,hsub,he3⟩ := Finset.exists_subset_card_eq h.many
  obtain ⟨w,x,p,y,q,z,r,hs,rfl,hr⟩ := inserted_side h.allowed
    (fun _ hx => hLeaf _ (hsub hx)) (h.side_forced he hLeaf hApart hsub he3)
  refine ⟨w,x,p,y,q,z,r,hs,Finset.Subset.antisymm ?_ hsub,hr⟩
  have hx := hsub (show x ∈ _ by simp)
  have hy := hsub (show y ∈ _ by simp)
  have hz := hsub (show z ∈ _ by simp)
  obtain ⟨_,⟨_,hxy,_⟩,_⟩ := hs.distinct h.allowed.inA.1
  intro t ht
  by_contra hnt
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hnt
  have hst : ({x,y,t} : Finset α) ⊆ anchors H b := Finset.insert_subset_iff.mpr
    ⟨hx,Finset.insert_subset_iff.mpr ⟨hy,Finset.singleton_subset_iff.mpr ht⟩⟩
  obtain ⟨v,hv⟩ := h.common_centre he hLeaf hApart hst
    (Finset.card_eq_three.mpr ⟨x,y,t,hxy,Ne.symm hnt.1,Ne.symm hnt.2.1,rfl⟩)
  obtain ⟨f,hf,hxf,hvf⟩ := hv x (by simp)
  obtain ⟨g,hg,hyg,hvg⟩ := hv y (by simp)
  obtain ⟨j,hj,htj,hvj⟩ := hv t (by simp)
  rw [leaf_only (hLeaf x hx) hs.mem₁ (by simp) hf hxf] at hvf
  rw [leaf_only (hLeaf y hy) hs.mem₂ (by simp) hg hyg] at hvg
  have hvw : v = w := by
    by_contra hn
    exact hs.ne₁₂ (eq_of_two_common h.allowed.inA.1 hs.mem₁ hs.mem₂ hn hvf
      (by simp) hvg (by simp))
  rw [hvw] at hvj
  rcases hs.eq_of_mem j hj hvj with rfl|rfl|rfl
  · exact hApart t ht x hx (adj_iff_incident.mpr ⟨hnt.1,_,hs.mem₁,htj,by simp⟩)
  · exact hApart t ht y hy (adj_iff_incident.mpr ⟨hnt.2.1,_,hs.mem₂,htj,by simp⟩)
  · exact hApart t ht z hz (adj_iff_incident.mpr ⟨hnt.2.2,_,hs.mem₃,htj,by simp⟩)

end PA757
