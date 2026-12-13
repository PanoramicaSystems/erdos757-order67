import ReuseLabel
/- The inverse two-triple arc operation only uses a degree-two point and an ordered pair on one of its incident triples.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem drop_arc (hw : w ∉ verts R) (p q u v : ℝ) :
    del (insert {p,q,w} (insert {u,v,w} R)) {w} = R := by
  ext e
  simp only [del,Finset.mem_filter,Finset.disjoint_singleton_right,Finset.mem_insert]
  exact ⟨fun h => h.1.elim (fun t => (h.2 (by rw [t];simp)).elim)
    (fun t => t.resolve_left (fun hh => h.2 (by rw [hh];simp))),
    fun h => ⟨.inr (.inr h),fun e' => hw (mem_verts_of_mem h e')⟩⟩

theorem arc_model (hw : w ∉ verts R) (size : R.card = 11)
    (s : Seventeen (insert {p,q,w} (insert {u,v,w} R)))
    (eq : K = insert {x,a,q} (insert {y,a,b} (insert {x,y,p} (insert {x,u,v} R)))) :
    Shown arc20List K := by
  obtain ⟨G,hg,f,c,l⟩ := family17 s
  have diff : ({p,q,w}:link) ≠ {u,v,w} := by
    intro h
    have m := s.v.edges
    rw [h,Finset.insert_eq_of_mem (Finset.mem_insert_self ..)] at m
    have := Finset.card_insert_le ({u,v,w}:link) R
    omega
  have deg2 : deg (insert {p,q,w} (insert {u,v,w} R)) w ≤ 2 := by
    have dz : deg R w = 0 := by by_contra! d; exact hw (mem_verts_of_deg_pos (by omega))
    have := Rings.deg_insert_le (insert {u,v,w} R) {p,q,w} w
    have := Rings.deg_insert_le R {u,v,w} w
    split_ifs at * <;> omega
  obtain ⟨k,hk,rfl⟩ := c.point (mem_verts_of_mem (show ({p,q,w}:link) ∈
    insert {p,q,w} (insert {u,v,w} R) by simp) (by simp : w ∈ ({p,q,w}:link)))
  rw [c.degree l hk] at deg2
  obtain ⟨r,hr,er⟩ := c.row_named (x:=u) (y:=v) (by simp) hk
  obtain ⟨t,ht,et⟩ := c.row_named (x:=p) (y:=q) (by simp) hk
  have ne : t ≠ r := fun h => diff (by rw [← et,← er,h])
  obtain ⟨m,n,mn,hm,hn,mk,nk,mp,nq⟩ := c.ordered ht et s.a.inA
  refine ⟨arc20Grid G r k m n,List.mem_flatMap.mpr ⟨_,hg,List.mem_flatMap.mpr
    ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,decide_eq_true deg2⟩,List.mem_flatMap.mpr
      ⟨_,hr,List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨ht,bne_iff_ne.mpr ne⟩,
        List.mem_map.mpr ⟨_,mn,rfl⟩⟩⟩⟩⟩,?_⟩
  let g := fun i => if i < 17 then (if i = k then x else f i) else
    if i = 17 then y else if i = 18 then a else b
  have same : ∀ i < 17, i ≠ k → g i = f i := by intro i hi ne;simp [g,hi,ne]
  have left := c.named_change hr er s.a.inA hk same
  have right := c.recycle l hk same
  rw [drop_arc hw] at right
  refine ⟨g,?_⟩
  simp only [arc20Grid,build_cons,right,left,put_cons,put_empty,unit_set,
    same m hm mk,same n hn nk,mp,nq,show g k = x by simp [g,hk],show g 17 = y from rfl,
    show g 18 = a from rfl,show g 19 = b from rfl]
  exact eq

#print axioms arc_model
end PA757.Review.Tables
