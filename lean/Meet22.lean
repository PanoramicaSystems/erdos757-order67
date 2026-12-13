import Pair22
/- At order 22 deletion at a leaf with two degree-two corners forces an adjacent pair of marks.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem Stage.marked (t : Stage K) (h : Shed K R e I d) (g : Marks R I) : False := by
  have he := t.he
  have l := he.light ten_leaf 18
  have m := t.vec.edges
  have v := t.score
  have := h.size
  have := h.bill
  have h3 : I.card = 3 := by
    by_contra ne
    have := h.three
    have := h.four
    exact h.toColdSet.nonsep g he (by omega) (by omega) (by omega)
  obtain ⟨y,hy,_,dy⟩ := h.dup h3
  have hf := h.toColdSet.repeated he (by omega) (by omega) g h3 hy dy
  by_cases all : ∀ z ∈ I, deg R z = 1
  · have := (h.star_case l he (by omega) (by omega) (by omega) h3 hf all).edges
    omega
  obtain ⟨p,q,z,eq,dp,aim⟩ := select_mark h.a h.sub g h3 hf all
  obtain ⟨T,D,b,w,r⟩ := h.post l he (by omega) (by omega) (by omega) g h3 eq dp aim
  rcases r.loc with ct|cross
  · by_cases cf : CutFree T
    · have u := r.free_case cf
      have := u.price
      have := u.size
      obtain ⟨w,dw⟩ := u.leaf
      have := (he.atom ten_leaf u.a cf (by omega) (by omega) dw).1.edges
      omega
    obtain ⟨F,W,f⟩ := r.cut_case l he (by omega) (by omega) (by omega) ct cf
    have := r.small
    by_cases two : W.card = 2
    · obtain ⟨C,u⟩ := f.small l (by omega) (by omega) r two
      have := u.price
      have := u.small
      obtain ⟨x,_,dx,_⟩ := u.two
      exact (l C u.a u.c (by omega) (by omega) (by omega)).1 x dx
    have := (f.large l (by omega) (by omega) r two).minimum
    omega
  have := (r.across l he (by omega) (by omega) (by omega) cross).edges
  omega

theorem one_side (a : InA K) (sub : R ⊆ K) (f : ({x,i,j}:link) ∈ K \ R)
    (hi : v ∈ ({i,j}:link)) (hj : w ∈ ({i,j}:link)) (h : (adjGraph R).Adj v w) : False := by
  obtain ⟨ne,e,he,ev,ew⟩ := adj_iff_incident.mp h
  have eq := eq_of_two_common a.1 (Finset.mem_sdiff.mp f).1 (sub he) ne
    (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) ev ew
  exact (Finset.mem_sdiff.mp f).2 (eq.symm ▸ he)

theorem Stage.cross_marks (t : Stage K) (h : Shed K R {u,x,y} I d)
    (ct : CornerCut K R {u,x,y} {x,i,a} {y,j,b}) (marks : I = {i,a,j,b}) :
    ∃ v ∈ ({i,a}:link), ∃ w ∈ ({j,b}:link), ∃ p, ({v,w,p}:link) ∈ R := by
  by_contra ex
  apply t.marked h
  refine ⟨h.a.inA.1,h.a.subcubic,h.low,?_⟩
  intro v hv w hw ne adj
  have split : ∀ z ∈ I, z ∈ ({i,a}:link) ∨ z ∈ ({j,b}:link) := by
    intro z hz
    simpa [marks,or_assoc] using hz
  have ef : ({x,i,a}:link) ∈ K \ R := by rw [ct.lost];simp
  have eg : ({y,j,b}:link) ∈ K \ R := by rw [ct.lost];simp
  obtain ⟨_,e,he,ev,ew⟩ := adj_iff_incident.mp adj
  obtain ⟨p,_,_,rfl⟩ := exists_third h.a.inA.1 he ev ew ne
  rcases split v hv with vi|vj <;> rcases split w hw with wi|wj
  · exact one_side t.a.inA h.small ef vi wi adj
  · exact ex ⟨v,vi,w,wj,p,he⟩
  · exact ex ⟨w,wi,v,vj,p,by rw [Finset.insert_comm];exact he⟩
  exact one_side t.a.inA h.small eg vj wj adj

#print axioms Stage.cross_marks
end PA757.Review.Tables
