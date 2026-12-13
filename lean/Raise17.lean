import Options17
/- Attaching labels to the two single-edge components in every degree-four case at 17.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem singles17 (h : Raised H F D x) (v : (verts F).card = 16)
    (cnt : (H \ F).card = 4) (hg : G ∈ highAtoms) (c : Label A G f)
    (fr : verts A ∩ verts D ⊆ ({f 0,f 1,f 2}:link)) (he : e.card = 3) (hr : r.card = 3)
    (eq : F = insert e (insert r A)) : Shown raisedList H := by
  obtain ⟨a,b,c₁,_,_,_,ee⟩ := Finset.card_eq_three.mp he
  obtain ⟨i,j,k,_,_,_,er⟩ := Finset.card_eq_three.mp hr
  let g : ℕ → ℝ := fun n => if n < 10 then f n else label [a,b,c₁,i,j,k,x] (n-10)
  have ge : put g [10,11,12] = e := by rw [ee];simp only [put_cons,put_empty];rfl
  have gr : put g [13,14,15] = r := by rw [er];simp only [put_cons,put_empty];rfl
  have ea : build g G = A :=
    (build_congr c.small (fun _ h => by simp [g,h])).trans c.eq.symm
  have eq' : F = build g (start17 G) := by
    unfold start17
    simp only [List.cons_append,List.nil_append,build_cons,ge,gr,ea,eq]
  have frames : build g frame17 = insert e (insert r {({f 0,f 1,f 2}:link)}) := by
    have e₀ : put g [0,1,2] = {f 0,f 1,f 2} := by simp only [put_cons,put_empty];rfl
    rw [frame17,build_cons,build_cons,build_cons,e₀,ge,gr,build_nil]
    ext w
    simp
    tauto
  refine raise_chart h v cnt hg eq' rfl ?_ ?_
  · have sub := h.s.sub
    rw [eq,verts_insert,verts_insert] at sub
    rw [frames,verts_insert,verts_insert,verts_singleton]
    intro z hz
    rcases Finset.mem_union.mp (sub hz) with a|a
    · exact Finset.mem_union_left _ a
    refine Finset.mem_union_right _ ?_
    rcases Finset.mem_union.mp a with b|b
    · exact Finset.mem_union_left _ b
    exact Finset.mem_union_right _ (fr (Finset.mem_inter.mpr ⟨b,hz⟩))
  rw [frames,eq]
  exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr c.support))

theorem raised17 (a : Admissible H) (c : Connected H) (b : slack H = 0)
    (v : (verts H).card = 17) (dx : deg H x = 4) : Shown raisedList H := by
  have h := raised a (by omega) dx
  have eq : touched (del H {x}) (linkDemands H (del H {x})) = comps (del H {x}) :=
    Finset.Subset.antisymm touch_sub (connected_meeting_links c
      (del_strict (mem_verts_of_deg_pos (by omega))))
  obtain ⟨A,B,C,ec,na,mb,mc,ab,ac,bc⟩ := split17 h eq b v
  have three : (touched (del H {x}) (linkDemands H (del H {x}))).card = 3 := by
    rw [eq,ec,Finset.card_insert_of_notMem (by simp [ab,ac]),Finset.card_pair bc]
  obtain ⟨G,hg,f,cl,fr⟩ := contacts17 h.s (h.b.trans b) three
    (show A ∈ touched (del H {x}) (linkDemands H (del H {x})) by rw [eq,ec];simp) na
  obtain ⟨r,er⟩ := Finset.card_eq_one.mp mb
  obtain ⟨s,es⟩ := Finset.card_eq_one.mp mc
  have clF : del H {x} = insert r (insert s A) := by
    have u := biUnion_comps h.s.adm.ha.edges_nonempty
    rw [ec,er,es] at u
    rw [← u]
    ext e
    simp
  have hr : r ∈ del H {x} := by rw [clF];simp
  have hs : s ∈ del H {x} := by rw [clF];simp
  exact singles17 h (by have := h.order;omega) ((single_loss_eq H x).trans dx) hg cl fr
    (h.s.adm.ha.1.card3 _ hr) (h.s.adm.ha.1.card3 _ hs) clF

#print axioms raised17
end PA757.Review.Tables
