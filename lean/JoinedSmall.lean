import JoinOne
/- Eliminating the one-edge and seventeen-point join via covers of the larger side.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q s i j x y z t u w l : ℝ}

variable {o : link}

namespace TwoView
variable (r : TwoView H K F D A B M x m)
include r

theorem serve_join (j : (K \ F).card = 1) (one : B.card = 1)
    (w : Seventeen A) (guard : Guard21) : False := by
  have pick : ∃ e ∈ D, Leads F D A B e := (r.choose j).resolve_right (by
    rintro ⟨e,he,t⟩
    exact r.swap.not_double one he t.1)
  obtain ⟨e,he,⟨u,ue,v,ve,ua,va,uv⟩,l⟩ := pick
  obtain ⟨f,g,o,h⟩ := four_start (by rw [r.num,j]) he
  obtain ⟨_,hf,hg,ho⟩ := h.mem
  obtain ⟨p,pf,pa⟩ := met_point (r.swap.covers_all one f hf)
  obtain ⟨q,qg,qa⟩ := met_point (r.swap.covers_all one g hg)
  obtain ⟨y,yo,ya⟩ := met_point (r.swap.covers_all one o ho)
  have vA : val A ≤ 0 := by rw [val_eq,w.v.verts,w.v.edges,w.v.cover];omega
  have := r.margin
  have cl := r.base.light A w.a w.c (by omega) (by omega) (by omega)
  let S : link := {u,v}
  have sz : S.card = 2 := Finset.card_pair uv
  have ss : S ⊆ e := Finset.insert_subset ue (Finset.singleton_subset_iff.mpr ve)
  have sa : S ⊆ verts A := Finset.insert_subset ua (Finset.singleton_subset_iff.mpr va)
  have sn : S.Nonempty := Finset.insert_nonempty _ _
  have no1 := r.deny_triple h (l _ ho h.eh.symm) ss pf qg
  have no2 := r.deny_triple h.swap34 (l _ hg h.eg.symm) ss pf yo
  have no3 := r.deny_triple h.swap23.swap34 (l _ hf h.ef.symm) ss qg yo
  obtain ⟨pq,np,nq⟩ := cl.distinct sn sa pa qa no1
  obtain ⟨py,_,ny⟩ := cl.distinct sn sa pa ya no2
  have qy := (cl.distinct sn sa qa ya no3).1
  rcases guard.serve A w S p q y sz sa (fun _ h _ k => r.no_share he (ss h) (ss k))
    pa qa ya pq py qy np nq ny (.inl w.v.verts) with t|t|t
  · exact no1 t
  · exact no2 t
  exact no3 t

theorem joined_one (j : (K \ F).card = 1) (one : A.card = 1) : False := by
  obtain ⟨⟨n,m,t⟩,v⟩ := r.lone one
  have := r.bill
  have := r.order
  have := r.edges
  have := r.cover
  exact r.base.down (T:=B) ⟨r.swap.a,r.swap.c,by omega,by omega,by omega,by omega⟩
    (fun _ w => r.swap.serve_join j one w)

#print axioms joined_one
end TwoView

end PA757.Review.Psi
