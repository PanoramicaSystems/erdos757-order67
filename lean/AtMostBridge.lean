module

public import AtMostInsert

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. The two old spokes forced by a newly forbidden copy.
-/

@[expose] public section

open E757
namespace PA757.AtMost

variable {α : Type*} [DecidableEq α] {F K : System α}
  {d p q r s x y a b : α} {e f g : Finset α}

/-- Two edges other than the support meet r,s separately at centre x. -/
def Bridge (F : System α) (d r s x : α) : Prop :=
  ∃ f ∈ F, ∃ g ∈ F, f ≠ {r,s,d} ∧ g ≠ {r,s,d} ∧ f ≠ g ∧
    r ∈ f ∧ s ∈ g ∧ x ∈ f ∧ x ∈ g

theorem Bridge.degree (h : Bridge F d r s x) : 2 ≤ deg F x := by
  obtain ⟨f,hf,g,hg,_,_,hne,_,_,hxf,hxg⟩ := h
  exact two_le_deg hf hg hxf hxg hne

theorem Bridge.contacts (h : Bridge F d r s x) (he : ({d,r,s} : Finset α) ∈ F) :
    2 ≤ deg F r ∧ 2 ≤ deg F s := by
  obtain ⟨f,hf,g,hg,hne,hne',_,hr,hs,_⟩ := h
  have hu : ({r,s,d} : Finset α) ∈ F := mem_of_perm he (by intro; tauto)
  exact ⟨two_le_deg hf hu hr (by simp) hne,two_le_deg hg hu hs (by simp) hne'⟩

theorem Bridge.unique (h : Bridge F d r s x) (h' : Bridge F d r s y) (ha : InA F)
    (he : ({d,r,s} : Finset α) ∈ F) (dr : deg F r ≤ 2) (ds : deg F s ≤ 2) : x = y := by
  obtain ⟨f,hf,g,hg,hn,hn',hne,hr,hs,hx,hx'⟩ := h
  obtain ⟨f',hf',g',hg',hn₂,hn₃,_,hr',hs',hy,hy'⟩ := h'
  have hu : ({r,s,d} : Finset α) ∈ F := mem_of_perm he (by intro; tauto)
  have hfe := (eq_of_two_of_deg dr hf hu hr (by simp) hn hf' hr').resolve_right hn₂
  have hge := (eq_of_two_of_deg ds hg hu hs (by simp) hn' hg' hs').resolve_right hn₃
  by_contra hnxy
  exact hne (eq_of_two_common ha.1 hf hg hnxy hx (hfe ▸ hy) hx' (hge ▸ hy'))

theorem bridge_of_copy (ha : InA F) (he : ({d,r,s} : Finset α) ∈ F)
    (dd : deg F d = 1) (dr : deg F r ≤ 2) (ds : deg F s ≤ 2) (pq : p ≠ q)
    (hn : ¬ F7Free (insert {p,q,d} F)) : ∃ x, (x = p ∨ x = q) ∧ Bridge F d r s x := by
  let R := F.erase ({r,s,d} : Finset α)
  have hsub : R ⊆ F := Finset.erase_subset _ _
  have hu : ({r,s,d} : Finset α) ∈ F := mem_of_perm he (by intro;tauto)
  have hd : d ∉ verts R := by
    intro h
    obtain ⟨f,hf,hdf⟩ := in_verts_iff.mp h
    exact (Finset.mem_erase.mp hf).1 (leaf_only dd hu (by simp) (hsub hf) hdf)
  have hn' : ¬ F7Free (insert {p,q,d} (insert {r,s,d} R)) := by
    unfold R
    rwa [Finset.insert_erase hu]
  rcases gadget_cases (ha.mono hsub).2 hd hn' with
    ⟨x,x',a,b,hx,hf,hg,_,_,_,nba,_⟩ | ⟨x,x',a,b,hx,hf,hg,_,_,_,nba,_⟩
  · have hne : ({x,r,a} : Finset α) ≠ {x,s,b} := by
      intro eq
      have hm : r ∈ ({x,s,b} : Finset α) := by rw [← eq]; simp
      have xr := (triple_ne ha.1 (hsub hf)).1
      have rs := (triple_ne ha.1 he).2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      tauto
    exact ⟨x,hx.imp And.left And.left,_,hsub hf,_,hsub hg,(Finset.mem_erase.mp hf).1,
      (Finset.mem_erase.mp hg).1,hne,by simp,by simp,by simp,by simp⟩
  · have hne : ({x,p,a} : Finset α) ≠ {x,q,b} := by
      intro eq
      have hm : p ∈ ({x,q,b} : Finset α) := by rw [← eq]; simp
      have xp := (triple_ne ha.1 (hsub hf)).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      tauto
    have hxe : x ∈ ({r,s,d} : Finset α) := by
      rcases hx with h|h <;> simp [h.1]
    have h3 := three_le_deg (hsub hf) (hsub hg) hu (by simp) (by simp) hxe
      hne (Finset.mem_erase.mp hf).1 (Finset.mem_erase.mp hg).1
    rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

end PA757.AtMost
