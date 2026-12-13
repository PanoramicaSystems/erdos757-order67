import TenDuties
/- Joining the ten-point duties and locating the unique leaf in every ten-point atom.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

theorem proved_tens (hg : G ∈ ten4 :: baseTens) : Proved 10 7 4 G := by
  simp only [baseTens,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · exact ten4_facts
  · exact ten0_facts
  · exact ten1_facts
  · exact ten2_facts
  exact ten3_facts

theorem ten_facts (a : Allowed H) (c : CutFree H) (v : Vector H 10 7 4) : Facts H 10 := by
  obtain ⟨G,hg,m⟩ := ten_base a.inA a.subcubic c v
  exact proved_tens (List.mem_cons_of_mem _ hg) _ v m

theorem ten_leaf : TenLeaf := fun _ a c h => ((ten_facts a c h.1).leaf (by decide)).2

theorem ten_tight (a : Admissible H) (c : Connected H) (b : slack H = 0)
    (n : (verts H).card = 10) : Facts H 10 := by
  obtain ⟨v,G,hg,m⟩ := ten_cplus a c b n
  exact proved_tens hg _ v m

def atomTens := [ten0,ten1]
def highAtoms := ten4 :: atomTens

theorem Chart.where_leaf (c : Chart H G 10 f) (v : Vector H 10 7 4) (dx : deg H x = 1)
    (len : G.length = 7) (h : onlyAt 10 G i L) : x = f i ∧ i < 10 :=
  onlyAt.point (c.slice (len.trans v.edges.symm)) h (Eligible.leaf dx)

theorem atom_charts (a : Allowed H) (c : CutFree H) (v : Atom H) :
    Shown atomTens H := by
  obtain ⟨G,hg,m⟩ := ten_base a.inA a.subcubic c v.1
  obtain ⟨x,dx⟩ := v.2
  simp only [baseTens,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact ⟨_,by simp [atomTens],m⟩
  · exact ⟨_,by simp [atomTens],m⟩
  · obtain ⟨f,cc⟩ := m.chart (n:=10) (by decide) v.1.verts.ge
    have := (cc.where_leaf v.1 dx rfl (L:=ten2Rec.blocks) (i:=10) (by decide)).2
    omega
  obtain ⟨f,cc⟩ := m.chart (n:=10) (by decide) v.1.verts.ge
  have := (cc.where_leaf v.1 dx rfl (L:=ten3Rec.blocks) (i:=10) (by decide)).2
  omega

structure Label (H : sys) (G : Grid) (f : ℕ → ℝ) : Prop extends Chart H G 10 f where
  rows : G.length = H.card
  leaf : deg H (f 0) = 1
  support : ({f 0,f 1,f 2}:link) ∈ H
  uniq : UniqueLeaf H

theorem labelled (v : Vector H 10 7 4) (m : Model G H) (hg : G ∈ highAtoms) :
    ∃ f, Label H G f := by
  have q : bounded 10 G ∧ G.length = 7 ∧ occ G 0 = 1 ∧ [0,1,2] ∈ G := by
    simp only [highAtoms,atomTens,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl <;> decide
  obtain ⟨f,c⟩ := m.chart q.1 v.verts.ge
  have len := q.2.1.trans v.edges.symm
  have h : G ∈ ten4 :: baseTens := by
    simp only [highAtoms,atomTens,List.mem_cons,List.not_mem_nil,or_false] at hg
    simp [baseTens]; tauto
  refine ⟨f,c,len,?_,?_,((proved_tens h H v m).leaf (by decide)).2⟩
  · exact (c.degree len (by decide : 0 < 10)).trans q.2.2.1
  simpa using c.edge q.2.2.2

theorem labels (a : Allowed H) (c : CutFree H) (v : Atom H) :
    ∃ G ∈ atomTens, ∃ f, Label H G f := by
  obtain ⟨G,hg,m⟩ := atom_charts a c v
  exact ⟨G,hg,labelled v.1 m (List.mem_cons_of_mem _ hg)⟩

#print axioms labels
#print axioms ten_leaf
#print axioms ten_tight
end PA757.Review.Tables
