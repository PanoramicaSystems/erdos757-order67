import ColdGrid
/- Every trimmed support restored after the cold triple insertion uses a pair of listed requests.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem arm_cold (sh : Shed K R e I d) (loss : ({v,i,j}:link) ∈ K \ R)
    (inside : ({i,j}:link) ⊆ I) : Given R true {i,j} ∧ ∀ x ∈ ({i,j}:link), ¬ Available R x := by
  have ij := (triple_ne sh.ka.inA.1 (Finset.mem_sdiff.mp loss).1).2.2
  exact ⟨⟨Finset.card_pair ij,inside.trans sh.sub,fun _ hu _ hv =>
    one_side sh.ka.inA sh.small loss hu hv,fun _ hu _ => sh.low _ (inside hu)⟩,
    fun _ hu => sh.cold _ (inside hu)⟩

theorem push_model (res : Residual20 K) (ct : CornerCut K R {u,v,w} r s)
    (vr : v ∈ r) (ws : w ∈ s)
    (sh : Shed K R {u,v,w} (anchors R (remark K R 0)) (remark K R 0))
    (new : e ∉ R) (hv : verts (insert e R) = verts R)
    (sev : Seventeen (insert e R)) : Shown push20List K := by
  obtain ⟨G,hg,f,c,l⟩ := family17 sev
  obtain ⟨t,ht,te⟩ := build_mem.mp (show e ∈ build f G by rw [← c.eq];simp)
  obtain ⟨cd,ml⟩ := c.drop_edge l new hv ht te
  have tr : 6 ≤ tau R := by have := sh.drop;have := res.v.cover;omega
  obtain ⟨i,a,_,_,_,rfl⟩ := exists_eq_triple (sh.ka.inA.1.card3 _ ct.edges.2.1) vr
  obtain ⟨j,b,_,_,_,rfl⟩ := exists_eq_triple (sh.ka.inA.1.card3 _ ct.edges.2.2) ws
  have marks := trim_ends sh.ka.inA ct sh.gone
  obtain ⟨gf,cf⟩ := arm_cold (v:=v) (i:=i) (j:=a) sh (by rw [ct.lost];simp)
    (by rw [marks];intro r hr;simp only [Finset.mem_insert,Finset.mem_singleton] at hr ⊢;tauto)
  obtain ⟨gg,cg⟩ := arm_cold (v:=w) (i:=j) (j:=b) sh (by rw [ct.lost];simp)
    (by rw [marks];intro r hr;simp only [Finset.mem_insert,Finset.mem_singleton] at hr ⊢;tauto)
  obtain ⟨P,hp,ep,sp⟩ := given_cold cd ml tr hg ht gf cf
  obtain ⟨Q,hq,eq,sq⟩ := given_cold cd ml tr hg ht gg cg
  let g : ℕ → ℝ := fun i => if i < 17 then f i else if i = 17 then u else if i = 18 then v else w
  have ag : ∀ i < 17, g i = f i := fun i h => ite_eq_left h
  have putSame {a : Row} (sa : ∀ i ∈ a, i < 17) : put g a = put f a :=
    congrArg List.toFinset (List.map_congr_left (fun i hi => ag i (sa i hi)))
  have main := (Finset.sdiff_union_of_subset sh.small).symm
  rw [ct.lost] at main
  simp only [Finset.insert_union,Finset.singleton_union] at main
  refine ⟨push20Grid G t P Q,List.mem_flatMap.mpr ⟨_,hg,List.mem_flatMap.mpr
    ⟨_,ht,List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr ⟨_,hq,rfl⟩⟩⟩⟩,g,?_⟩
  rw [push20Grid,build_cons,build_cons,build_cons,build_congr cd.small ag,← cd.eq,
    put_cons,put_cons,put_cons,put_empty,put_cons,put_cons,putSame sp,putSame sq,ep,eq]
  simpa only [unit_set,show g 17 = u from rfl,show g 18 = v from rfl,show g 19 = w from rfl] using main

#print axioms push_model
end PA757.Review.Tables
