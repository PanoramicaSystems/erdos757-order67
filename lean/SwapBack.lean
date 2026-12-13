import PickPoles
/- Reconstructing the corner after undoing the cut that separates the two sides.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

theorem BothRead.swap_back {o r : ℕ}
    (ct : CornerCut K R {u,v,w} {v,i,a} {w,j,b})
    (four : D4 i a j b)
    (h : Divided R L D B {i,a,j,b} i j (g l) (f k) (remark K R 0))
    (c : BothRead D B s t f g)
    (hk : k ∈ s.hubs) (sk : k < s.n)
    (hl : l ∈ t.hubs) (sl : l < t.n)
    (mn : (m,n) ∈ poles8or10 s k) (sm : m < s.n) (sn : n < s.n)
    (mi : f m = i) (nj : f n = j)
    (ho : o ∈ combined s t k l) (oa : combine s.n f g v w o = a)
    (hr : r ∈ combined s t k l) (rb : combine s.n f g v w r = b) :
    Shown swap20List K := by
  obtain ⟨ia,_,ib,aj,ab,jb⟩ := four
  let φ := combine s.n f g v w
  let F := fun i => if i = k then u else φ i
  have adv {x y : ℕ} {a b : ℝ} (hx : φ x = a) (hy : φ y = b) (ne : a ≠ b) : x ≠ y :=
    fun eq => ne (by rw [← hx,← hy,eq])
  have pm := (c.fst v w sm).trans mi
  have pn := (c.fst v w sn).trans nj
  have pk := c.fst v w sk
  have om := adv oa pm ia.symm
  have on' := adv oa pn aj
  have ok := adv oa pk (h.away (x:=a) (by simp)).symm
  have rm := adv rb pm ib.symm
  have rn := adv rb pn jb.symm
  have rk := adv rb pk (h.away (x:=b) (by simp)).symm
  have opt : (o,r) ∈ options20 s t k l m n :=
    mem_picks (List.mem_filter.mpr ⟨ho,by simp [om,on',ok]⟩)
      (List.mem_filter.mpr ⟨hr,by simp [rm,rn,rk]⟩) (adv oa rb ab)
  have old : build F (omitLabel s.grid k) = D.erase {i,j,f k} := by
    rw [← omit_leaf h.inD (show f k ∈ ({i,j,f k}:link) by simp) h.q_leaf]
    exact c.left.c.recycle c.left.m sk (fun r hr ne => by simp [F,φ,ne,c.fst v w hr])
  have large : ∀ r, F (s.n+r) = φ (s.n+r) := by
    intro r
    simp [F,show s.n+r ≠ k by omega]
  have rightOld : build F (rename (s.n+·) t.grid) = B := by
    rw [build_rename,c.right.c.eq]
    exact build_congr c.right.c.small (fun r hr => (large r).trans (c.snd v w hr))
  have nn := c.n
  have fm : F m = i := by
    have mk := adv pm pk (h.away h.left).symm
    exact (ite_eq_right mk : F m = φ m).trans pm
  have fn : F n = j := by
    have nk := adv pn pk (h.away h.right).symm
    exact (ite_eq_right nk : F n = φ n).trans pn
  have fk : F k = u := ite_eq_left rfl
  have fo : F o = a := (ite_eq_right ok : F o = φ o).trans oa
  have fr : F r = b := (ite_eq_right rk : F r = φ r).trans rb
  have fl : F (s.n+l) = g l := (large l).trans (c.snd v w sl)
  have fv : F 18 = v := by simp [F,φ,show 18 ≠ k by omega]
  have fw : F 19 = w := by simp [F,φ,show 19 ≠ k by omega]
  have eq := (Finset.sdiff_union_of_subset ct.sub.1).symm
  rw [ct.lost,unchange h] at eq
  simp only [Finset.insert_union,Finset.singleton_union] at eq
  refine ⟨swap20Grid s t k l m n o r,List.mem_flatMap.mpr
    ⟨_,c.mem,List.mem_flatMap.mpr ⟨_,hk,List.mem_flatMap.mpr ⟨_,hl,List.mem_flatMap.mpr
      ⟨_,mn,List.mem_map.mpr ⟨_,opt,rfl⟩⟩⟩⟩⟩,F,?_⟩
  simp only [swap20Grid,build_cons,build_append,put_cons,put_empty,unit_set,fm,fn,fo,fr,
    fk,fl,fv,fw,old,rightOld]
  exact eq

#print axioms BothRead.swap_back
end PA757.Review.Tables
