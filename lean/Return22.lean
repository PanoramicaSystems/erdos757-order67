import Meet22
/- Which marks survive on the opposite side after replacing one point of a triple.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem complement (ak : InA K) (sb : R ⊆ K) (h : ({x,i,a}:link) ∈ K \ R)
    (v0 : v ∈ ({i,a}:link)) (e : ({v,w,p}:link) ∈ R) :
    ∃ y ∈ ({i,a}:link), y ≠ v ∧ y ≠ w ∧ ({x,i,a}:link) = {x,v,y} := by
  have ha := (Finset.mem_sdiff.mp h).1
  have ne := (triple_ne ak.1 ha).2.2
  have vw := (triple_ne ak.1 (sb e)).1
  have out : w ∉ ({i,a}:link) := by
    intro hw
    have eq := eq_of_two_common ak.1 ha (sb e) vw
      (Finset.mem_insert_of_mem v0) (Finset.mem_insert_of_mem hw) (by simp) (by simp)
    exact (Finset.mem_sdiff.mp h).2 (eq.symm ▸ e)
  rcases Finset.mem_insert.mp v0 with eq|eq
  · subst v
    exact ⟨a,by simp,ne.symm,fun hh => out (by simp [← hh]),rfl⟩
  rw [Finset.mem_singleton.mp eq]
  exact ⟨i,by simp,ne,fun hh => out (by simp [← hh]),by rw [Finset.pair_comm i]⟩

theorem opposite (he : Prior 17) (h : Divided R L A B I i j p q d)
    (ca : Core A) (cb : Core B) (m : R.card < 17) (v0 : cost L (pins (insert p I)) ≤ 204)
    (hx : x ∈ I) (xi : x ≠ i) (xj : x ≠ j) : contact B p x := by
  have bx : x ∈ verts B := by
    have xl := h.kept (h.residue.sub hx)
    rw [← h.split,verts_union] at xl
    refine (Finset.mem_union.mp xl).resolve_left ?_
    intro xa
    have dx := h.low_for h.hd (Finset.mem_insert_of_mem hx)
    have t := ca.hot h.inq xa (by rw [h.q_leaf];decide) dx (h.no_both_d he m v0 hx)
    obtain ⟨e,ee,qe,xe⟩ := t.2.1
    rw [leaf_only h.q_leaf h.inD (by simp) ee qe] at xe
    simp [xi,xj,(h.away hx).symm] at xe
  exact cb.hot h.inp bx (h.low_for h.hb (by simp)) (h.low_for h.hb (by simp [hx]))
    (h.no_both_b he m v0 hx)

theorem unchange (h : Divided R L A B I i j p q d) :
    R = insert {i,j,p} (A.erase {i,j,q} ∪ B) := by
  have no : ({i,j,q}:link) ∉ B := fun hh =>
    Finset.disjoint_left.mp h.disjoint h.inq (mem_verts_of_mem hh (by simp))
  have eq : L.erase {i,j,q} = A.erase {i,j,q} ∪ B := by
    rw [← h.split]
    ext e
    simp only [Finset.mem_union,Finset.mem_erase]
    by_cases he : e = {i,j,q} <;> simp [he,no]
  rw [← eq,h.eq,Finset.erase_insert h.new,Finset.insert_erase h.old]

theorem Stage.rebuild (t : Stage K) (h : Shed K R {u,x,y} I d)
    (ct : CornerCut K R {u,x,y} {x,i,a} {y,j,b}) (marks : I = {i,a,j,b}) :
    Shown swapList K := by
  obtain ⟨v,vi,w,wj,p,old⟩ := t.cross_marks h ct marks
  have left : v ∈ I := by rw [marks];simp at vi ⊢;tauto
  have right : w ∈ I := by rw [marks];simp at wj ⊢;tauto
  have he := t.he
  have l := he.light ten_leaf 18
  have := h.size
  have := t.score
  have := t.vec.edges
  have := h.bill
  have := h.four
  obtain ⟨q,L,g⟩ := h.toColdSet.replace left right old
  obtain ⟨A,B,r,cfA,cfB,pa,pb,va,vb,price⟩ :=
    g.sides l he (by omega) (by omega) h.three h.four (by omega)
  have := g.card
  have := Finset.card_le_card (isClosedIn_of_mem_comps r.hd).1
  have := Finset.card_le_card (isClosedIn_of_mem_comps r.hb).1
  have ca := core he ⟨g.allowed.component r.hd,cfA,pa,va⟩ (by omega) (by omega)
  have cb := core he ⟨g.allowed.component r.hb,cfB,pb,vb⟩ (by omega) (by omega)
  have bill := g.cost_bound
  have ef : ({x,i,a}:link) ∈ K \ R := by rw [ct.lost];simp
  have eg : ({y,j,b}:link) ∈ K \ R := by rw [ct.lost];simp
  obtain ⟨a',ha,av,aw,ea⟩ := complement t.a.inA h.small ef vi old
  obtain ⟨b',hb,bw,bv,eb⟩ := complement t.a.inA h.small eg wj
    (p:=p) (w:=v) (by rw [Finset.insert_comm]; exact old)
  have oa := opposite he r ca cb (by omega) (by omega)
    (show a' ∈ I by rw [marks];simp at ha ⊢;tauto) av aw
  have ob := opposite he r ca cb (by omega) (by omega)
    (show b' ∈ I by rw [marks];simp at hb ⊢;tauto) bv bw
  have eq := (Finset.sdiff_union_of_subset h.small).symm
  rw [ct.lost,ea,eb,unchange r] at eq
  simp only [Finset.insert_union,Finset.singleton_union] at eq
  exact return_charts ca cb r.q_leaf r.inD oa ob eq

#print axioms Stage.rebuild
end PA757.Review.Tables
