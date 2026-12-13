import CubicNotes
/- Recovering all the missing triples from one singleton link and two doubleton links.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem lost_pair (a : InA K) (h : verts K \ verts R = {x,y})
    (u : e ∈ K \ R) (s : (e ∩ verts R).card = 2) :
    ∃ i ∈ ({x,y}:link), e = insert i (e ∩ verts R) := by
  have he := (Finset.mem_sdiff.mp u).1
  have := a.1.card3 _ he
  have := Finset.card_sdiff_add_card_inter e (verts R)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (e \ verts R).card = 1 by omega)
  have sub := Finset.sdiff_subset_sdiff (edge_subset_verts he) (Finset.Subset.refl (verts R))
  rw [h,hi] at sub
  have eq := Finset.sdiff_union_inter e (verts R)
  rw [hi,Finset.singleton_union] at eq
  exact ⟨i,Finset.singleton_subset_iff.mp sub,eq.symm⟩

theorem lost_one (a : InA K) (h : verts K \ verts R = {x,y})
    (u : e ∈ K \ R) (s : e ∩ verts R = {z}) :
    e = {x,y,z} := by
  have he := (Finset.mem_sdiff.mp u).1
  have := a.1.card3 _ he
  have hh := Finset.card_sdiff_add_card_inter e (verts R)
  rw [s,Finset.card_singleton] at hh
  have sub := Finset.sdiff_subset_sdiff (edge_subset_verts he) (Finset.Subset.refl (verts R))
  rw [h] at sub
  have eq := Finset.eq_of_subset_of_card_le sub (by have : ({x,y}:link).card ≤ 2 := Finset.card_le_two;omega)
  have ee := Finset.sdiff_union_inter e (verts R)
  rw [eq,s] at ee
  simpa using ee.symm

theorem recover (a : InA K) (sub : R ⊆ K) (h : verts K \ verts R = {x,y})
    (l : linkDemands K R = FiveList z r s) (he : r.card = 2) (hf : s.card = 2) :
    ∃ u v w, w ∈ ({u,v}:link) ∧
      K = insert {u,v,z} (insert (insert u r) (insert (insert w s) R)) := by
  have hd : (verts K \ verts R).card ≤ 2 := by rw [h]; exact Finset.card_le_two
  obtain ⟨d,hd',ed⟩ := linkDemands_mem.mp (show ({z}:link) ∈ linkDemands K R by rw [l];simp [FiveList])
  obtain ⟨e,ee,er⟩ := linkDemands_mem.mp (show r ∈ linkDemands K R by rw [l];simp [FiveList])
  obtain ⟨t,et,es⟩ := linkDemands_mem.mp (show s ∈ linkDemands K R by rw [l];simp [FiveList])
  have diff : K \ R = {d,e,t} := by
    refine Finset.Subset.antisymm ?_ (by simp [Finset.insert_subset_iff,hd',ee,et])
    intro g hg
    have hm : g ∩ verts R ∈ linkDemands K R := linkDemands_mem.mpr ⟨_,hg,rfl⟩
    rw [l,FiveList] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
    rcases hm with q|q|q
    · exact .inl (links_inj a hd hg hd' (q.trans ed.symm))
    · exact .inr (.inl (links_inj a hd hg ee (q.trans er.symm)))
    exact .inr (.inr (links_inj a hd hg et (q.trans es.symm)))
  have ed' := lost_one a h hd' ed
  obtain ⟨u,hu,eu⟩ := lost_pair a h ee (by rwa [er])
  obtain ⟨w,hw,ew⟩ := lost_pair a h et (by rwa [es])
  rw [er] at eu
  rw [es] at ew
  have eq := (Finset.sdiff_union_of_subset sub).symm
  rw [diff,ed',eu,ew] at eq
  simp only [Finset.insert_union,Finset.singleton_union] at eq
  rcases Finset.mem_insert.mp hu with ux|uy
  · subst u
    exact ⟨x,y,w,hw,eq⟩
  rw [Finset.mem_singleton.mp uy] at eq
  exact ⟨y,x,w,by rwa [Finset.pair_comm],by rw [Finset.insert_comm y x];exact eq⟩

#print axioms recover
end PA757.Review.Tables
