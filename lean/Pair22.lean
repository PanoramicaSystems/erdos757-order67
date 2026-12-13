import JoinedTens
import ReverseFive
/- Direct restoration in the presence of an incompatible pair of total degree four.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem crossing {r : link} (ca : Core A) (cb : Core B) (t : FiveSides R A B d z r s)
    (e : Spans A B r) (h : Spans A B s) (ak : InA K) (sb : R ⊆ K)
    (lost : verts K \ verts R = {x,y}) (l : linkDemands K R = FiveList z r s) :
    Shown crossList K := by
  obtain ⟨i,ia,a,ab,ei⟩ := e
  obtain ⟨j,ja,b,bb,ej⟩ := h
  have ir : i ∈ r := by simp [ei]
  have ar : a ∈ r := by simp [ei]
  have js : j ∈ s := by simp [ej]
  have bs : b ∈ s := by simp [ej]
  have dz := (deg_mono t.sides.sub z).trans (t.lm _ t.hz t.pos)
  have low : ∀ w ∈ r, deg R w ≤ 2 := fun _ hw => t.lm _ (t.sub hw) (t.mark hw)
  have low' : ∀ w ∈ s, deg R w ≤ 2 := fun _ hw => t.lm _ (t.swap.sub hw) (t.swap.mark hw)
  have c1 := ca.hot t.za ia dz ((deg_mono t.sides.sub i).trans (low i ir)) (t.onA ir bs bb)
  have c2 := ca.hot t.za ja dz ((deg_mono t.sides.sub j).trans (low' j js)) (t.swap.onA js ar ab)
  have c3 := cb.hot ab bb ((deg_mono t.sides.rev.sub a).trans (low a ar))
    ((deg_mono t.sides.rev.sub b).trans (low' b bs)) (t.onB ar bs)
  obtain ⟨u,v,w,hw,eq⟩ := recover ak sb lost l t.he t.hf
  rw [ei,ej,← t.sides.union] at eq
  exact direct_charts ca cb c1 c2 c3 hw eq

structure Stage (K : sys) : Prop where
  he : Prior 17
  a : Allowed K
  c : CutFree K
  vec : Vector K 22 17 9

namespace Stage
variable (r : Stage K)
include r

theorem score : val K ≤ 36 := by
  rw [val_eq,r.vec.verts,r.vec.edges,r.vec.cover]
  omega

theorem direct (hx : x ∈ verts K) (hy : y ∈ verts K)
    (ip : Incomp K x y) (d4 : deg K x + deg K y = 4) : Shown crossList K := by
  have m := r.vec.edges
  have v := r.score
  have a := r.a
  have c := r.c
  have he := r.he
  obtain ⟨iso,ne,drop,gone,sz,price⟩ := he.pair_data a c m.le (by omega) hx hy ip d4.ge
  have av := he.all_free a c m.le (by omega) _ hx
  have l := he.light ten_leaf 18
  have sp := del_ssubset (pair_subset hx hy) (by simp)
  by_cases sh : Share K x y
  · obtain ⟨z,e,f,h,links⟩ := five_from_links a c hx hy ne sh d4 iso av
    have bill := (Narrow.pair sh).incomp a.inA hx hy ne ip
    obtain ⟨A,B,t,p,q,g⟩ := h.low he l (by omega) (by omega) (by omega)
    have := g.price
    have := g.sides.m
    have := g.left.min
    have := g.right.min
    have ca := core he g.left (by omega) (by omega)
    have cb := core he g.right (by omega) (by omega)
    have lost : verts K \ verts (del K {x,y}) = {x,y} :=
      (Finset.eq_of_subset_of_card_le (removed_subset (pair_subset hx hy))
        (by rw [removed_count (pair_subset hx hy),iso,add_zero])).symm
    exact crossing ca cb t p q a.inA sp.1 lost links
  exfalso
  have hd : (verts K \ verts (del K {x,y})).card ≤ 2 := by
    rw [removed_count (pair_subset hx hy),Finset.card_pair ne,iso]
  apply av.not_meet_links a.inA (del_pair_subset K x y)
  exact l.serve he (a.mono sp.1) (c.remark sp) ((low_zero K).remarkable a sp.1)
    (linkDemands_marks 0) (linkDemands_pairList a.inA hd) (linkDemands_freePairs a.inA sp.1)
    (fun _ h => linkDemands_of_del_size a.inA h) (by omega) (by omega)
    (.inr ⟨by omega,fun _ h => nonadj_links a.inA sh iso h⟩)
end Stage

#print axioms Stage.direct
end PA757.Review.Tables
