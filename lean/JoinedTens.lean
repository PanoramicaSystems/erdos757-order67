import DoubleCharts
/- Gluing the labels along the prescribed point pairs for both restorations.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem unit_set (a : ℝ) : insert a (∅:link) = {a} := by simp

theorem direct_charts (ca : Core A) (cb : Core B)
    (p : contact A z i) (h₂ : contact A z j) (h : contact B a b)
    (hv : w ∈ ({x,y}:link))
    (eq : H = insert {x,y,z} (insert {x,i,a} (insert {w,j,b} (A ∪ B)))) :
    Shown crossList H := by
  obtain ⟨G,hg,f,c⟩ := labels ca.a ca.c ca.h
  obtain ⟨G',hg',g,c'⟩ := labels cb.a cb.c cb.h
  obtain ⟨r,s,t,hv',rfl,rfl,rfl⟩ := c.visits p h₂
  obtain ⟨k,l,hk,rfl,rfl⟩ := c'.arm h
  obtain ⟨d,hd,ed⟩ : ∃ d ∈ [20,21], side f g x y d = w := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨20,by decide,side_x⟩
    exact ⟨21,by decide,side_y⟩
  refine ⟨_,List.mem_flatMap.mpr ⟨G,hg,List.mem_flatMap.mpr ⟨G',hg',
    List.mem_flatMap.mpr ⟨(r,s,t),hv',List.mem_flatMap.mpr ⟨(k,l),hk,
      List.mem_map.mpr ⟨d,hd,rfl⟩⟩⟩⟩⟩,side f g x y,?_⟩
  have vr : r < 10 ∧ s < 10 ∧ t < 10 := by simp [visits] at hv';omega
  have vk : k < 10 ∧ l < 10 := by simp [arms] at hk;omega
  rw [eq]
  simp only [crossGrid,build_cons,build_append,put_cons,put_empty,unit_set,c.left,c'.right,
    side_x,side_y,ed,side_l vr.1,side_l vr.2.1,side_l vr.2.2,side_r vk.1,side_r vk.2]

theorem return_charts (ca : Core A) (cb : Core B) (dq : deg A q = 1) (ha : ({i,j,q}:link) ∈ A)
    (a1 : contact B p a) (a2 : contact B p b)
    (eq : H = insert {u,x,y} (insert {x,i,a} (insert {y,j,b}
      (insert {i,j,p} (A.erase {i,j,q} ∪ B))))) : Shown swapList H := by
  obtain ⟨G,hg,f,c⟩ := labels ca.a ca.c ca.h
  obtain ⟨G',hg',g,c'⟩ := labels cb.a cb.c cb.h
  obtain ⟨r,s,t,hv,rfl,rfl,rfl⟩ := c'.visits a1 a2
  obtain ⟨rfl,pt⟩ := c.poles dq ha ca.a.inA
  have er : ({i,j,f 0}:link) = {f 0,f 1,f 2} := leaf_only c.leaf c.support (by simp) ha (by simp)
  have ep : ({i,j,g r}:link) = {f 1,f 2,g r} := by
    rcases pt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact Finset.insert_comm ..
  obtain ⟨k,l,hk,ik,jl⟩ : ∃ k l, (k,l) ∈ [(1,2),(2,1)] ∧ i = f k ∧ j = f l := by
    rcases pt with h|h
    · exact ⟨1,2,by decide,h⟩
    exact ⟨2,1,by decide,h⟩
  let o := fun k : ℕ => if k = 0 then u else f k
  have zero : side o g x y 0 = u := by simp [side,o]
  have pos : ∀ k, 0 < k → k < 10 → side o g x y k = f k := by
    intro k h h'
    simp [side_l h',o,Nat.ne_of_gt h]
  have lo := c.lower (List.mem_cons_of_mem ten4 hg) _ pos
  refine ⟨_,List.mem_flatMap.mpr ⟨G,hg,List.mem_flatMap.mpr ⟨G',hg',
    List.mem_flatMap.mpr ⟨(r,s,t),hv,List.mem_map.mpr ⟨(k,l),hk,rfl⟩⟩⟩⟩,side o g x y,?_⟩
  have vr : r < 10 ∧ s < 10 ∧ t < 10 := by simp [visits] at hv;omega
  have vk : 0 < k ∧ k < 10 ∧ 0 < l ∧ l < 10 := by simp at hk;omega
  rw [eq,er,ep,ik,jl]
  simp only [swapGrid,build_cons,build_append,put_cons,put_empty,unit_set,lo,c'.right,zero,
    side_x,side_y,pos k vk.1 vk.2.1,pos l vk.2.2.1 vk.2.2.2,pos 1 (by decide) (by decide),
    pos 2 (by decide) (by decide),side_r vr.1,side_r vr.2.1,side_r vr.2.2]

#print axioms direct_charts
#print axioms return_charts
end PA757.Review.Tables
