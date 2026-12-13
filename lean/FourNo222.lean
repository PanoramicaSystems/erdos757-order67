module

public import FourTerminal

/-!
Pan Arabica Systems, private, 12 December 2026.
Section 8. The remaining links can be restored one point below the
minimum transversal number, ruling out an edge of three degree-two points.
-/

@[expose] public section
open E757
namespace PA757
variable {α : Type*} [DecidableEq α] {H R L D B : System α}
    {x u v w i a j b p q t y z : α}
    {f S : Finset α}

namespace Four.Layout
variable (h : Layout H R L D B x u v w i a j b p q)
include h

theorem restore (hs : IsTransversal L S)
    (hv : (i ∈ S ∧ b ∈ S) ∨ (j ∈ S ∧ a ∈ S)) :
    IsTransversal (del H {x}) (insert u S) := by
  have hr : IsTransversal R S := by
    intro e he
    by_cases eq : e = {i,j,p}
    · rcases hv with ⟨hi,_⟩|⟨hj,_⟩
      · exact ⟨i,Finset.mem_inter.mpr ⟨by simp [eq],hi⟩⟩
      · exact ⟨j,Finset.mem_inter.mpr ⟨by simp [eq],hj⟩⟩
    exact hs _ (h.pieces.survives he eq)
  intro e he
  by_cases hm : e ∈ R
  · exact isTransversal_mono (Finset.subset_insert _ _) hr _ hm
  have ho := Finset.mem_sdiff.mpr ⟨he,hm⟩
  rw [h.arm.cut.lost] at ho
  simp only [Finset.mem_insert,Finset.mem_singleton] at ho
  rcases ho with rfl|rfl|rfl
  · exact ⟨u,Finset.mem_inter.mpr ⟨by simp,by simp⟩⟩
  · rcases hv with ⟨hi,_⟩|⟨_,ha⟩
    · exact ⟨i,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hi⟩⟩
    · exact ⟨a,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem ha⟩⟩
  · rcases hv with ⟨_,hb⟩|⟨hj,_⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hb⟩⟩
    · exact ⟨j,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hj⟩⟩

theorem extend (k : Pick H x u p f t y z)
    (hs : IsTransversal (del H {x}) (insert u S)) (ht : t ∈ S) (hy : y ∈ S ∨ z ∈ S) :
    IsTransversal H (insert u S) := by
  obtain ⟨_,e,he,hxe,hue⟩ := adj_iff_incident.mp h.source.adj
  have ef : e ≠ f := fun eq => k.miss (eq ▸ hue)
  have eg : e ≠ {x,y,z} := fun eq => k.miss_u (eq ▸ hue)
  intro g hg
  by_cases hx : x ∈ g
  · rcases eq_of_three_of_deg h.source.dx.le he k.first k.second
      hxe k.incident (by simp) ef eg k.distinct hg hx with eq|eq|eq
    · exact ⟨u,Finset.mem_inter.mpr ⟨eq.symm ▸ hue,by simp⟩⟩
    · exact ⟨t,Finset.mem_inter.mpr ⟨eq.symm ▸ k.terminal,Finset.mem_insert_of_mem ht⟩⟩
    · rcases hy with hy|hz
      · exact ⟨y,Finset.mem_inter.mpr ⟨by simp [eq],Finset.mem_insert_of_mem hy⟩⟩
      · exact ⟨z,Finset.mem_inter.mpr ⟨by simp [eq],Finset.mem_insert_of_mem hz⟩⟩
  exact hs g (mem_del_of_not_mem hg hx)


theorem impossible [Infinite α] : False := by
  obtain ⟨f,t,y,z,k⟩ := h.choose
  have hits : ∃ s, (s = y ∨ s = z) ∧ Selection D B i j a b t s := by
    rcases h.serve k with hy|hz
    · exact ⟨y,.inl rfl,hy⟩
    · exact ⟨z,.inr rfl,hz⟩
  obtain ⟨s,hs,T,P,hT,hP,hh,ht,hS⟩ := hits
  have hcombined := h.pieces.union hT hP
  have hr := h.restore hcombined.1 (hh.imp
    (fun c => ⟨Finset.mem_union_left _ c.1,Finset.mem_union_right _ c.2⟩)
    (fun c => ⟨Finset.mem_union_left _ c.1,Finset.mem_union_right _ c.2⟩))
  have htau := tau_le_card (h.extend k hr ht
    (hs.imp (fun e : s = y => e ▸ hS) (fun e : s = z => e ▸ hS)))
  have hcost := hcombined.2
  have h₁ := Finset.card_insert_le u (T ∪ P)
  have h₂ := (h.source.cd x h.source.dx).tau_eq
  have h₃ := h.arm.cut.drop
  have h₄ := h.pieces.tau_eq
  omega

end Four.Layout

/-- Section 8. No edge of a least counterexample consists of three
degree-two points. -/
theorem Minimum.no222 [Infinite α] (h : Minimum H) (cd : CubicDeletion H)
    (hl : Low α H.card (H.card+1)) (ht : SmallTools α H.card (H.card+1)) : No222 H := by
  by_contra hn
  obtain ⟨x,u,v,w,c⟩ := Four.candidate h cd hl ht hn
  obtain ⟨R,L,D,B,i,a,j,b,p,q,hc⟩ := c.layout
  exact hc.impossible

end PA757
