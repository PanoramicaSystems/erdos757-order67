import SmallPairs

/-!
An order-free split is pinned to order fourteen by the closed theorem
and the congruence of the larger side. At least one of its three shared
points has degree two in B.
-/

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1400000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f P Q : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

variable [laws : Laws]
include laws

lemma Factored.counts (o : Factored H A B x y z) :
    (verts H).card = 14 ∧ A.card = 4 ∧ (verts B).card = 10 ∧ B.card = 8 ∧ τ B = 4 := by
  have k := o.toTriad
  have := k.vc
  have := o.seven
  obtain ⟨l,r'⟩ := o.gaps
  have := k.cb
  have := o.right.eq
  have sm : (verts H).card ≤ 14 := by
    by_contra! big
    apply complete_exclusion H
    refine ⟨k.tight.q,k.joined,big,by have := k.tight.eq; omega,A,B,k.eq,k.dis,k.ca,k.cb,?_⟩
    rw [k.inter]
    simp [k.xy,k.xz,k.yz]
  omega

lemma Factored.someTwo (o : Factored H A B x y z) : deg B x = 2 ∨ deg B y = 2 ∨ deg B z = 2 := by
  have k := o.toTriad
  obtain ⟨v,_,ten,_,_⟩ := o.counts
  have dx := o.degree.1
  have dy := o.rot.degree.1
  have dz := o.rot.rot.degree.1
  have := pos k.bx
  have := pos k.by'
  have := pos k.bz
  by_contra! none
  obtain ⟨R,u,v',a,b,c,d,eq,p⟩ := o.peelAtTen ten (by omega) (by omega) (by omega)
  obtain ⟨T,t⟩ := p.h.q.clean.opt
  have sub := Finset.union_subset t.sub p.supported
  have i := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint (p.avoid T t),t.2] at i
  have six : ({u,v',a,b,c,d} : Pts).card = 6 := by
    have h := List.toFinset_card_of_nodup p.distinct
    simpa using h
  have := p.gap
  have := p.h.eq
  omega

lemma Factored.boundary (o : Factored H A B x y z) (dx : deg B x = 2) :
    ∃ (t : Fin 3) (g : Fin 9 → ℕ), Function.Injective g ∧ del B {x} = Block.edges g t ∧
      (verts B).erase x = Finset.univ.image g ∧ {y,z} = ({g 1,g 2} : Pts) := by
  have k := o.toTriad
  obtain ⟨_,_,ten,eight,_⟩ := o.counts
  have av := o.right.avail (by decide) k.bx
  obtain ⟨_,fy,fz⟩ := o.degree
  let D := del B {x}
  let V := (verts B).erase x
  obtain ⟨s,h,eq⟩ := o.right.delete k.bx
  have := av.drop k.qb.clean
  obtain rfl : s = 6 := by omega
  have vd := Finset.card_erase_add_one k.bx
  have md := delCount B x
  have l : Lock D V y z := ⟨h,Finset.mem_erase.mpr ⟨k.xy.symm,k.by'⟩,
    Finset.mem_erase.mpr ⟨k.xz.symm,k.bz⟩,k.yz,fy,fz⟩
  have gd : V.card = D.card + 3 := by unfold V D; omega
  have conn : ∀ a ∉ V, Joined (insert {a,y,z} D) := by
    intro a na
    obtain ⟨_,u,_,v,c,_⟩ := l.h.add l.hx l.hy l.ne (l.h.apart l.hx l.hy l.ne fy fz) na
    exact joinedSmall u.q (by have := Finset.card_le_card u.sub; omega)
  obtain ⟨t,g,p⟩ := l.openBlock gd.ge conn
  have full : D = Block.edges g t := (Finset.eq_of_subset_of_card_le p.sub
    (by rw [p.toWhole.rem.six]; unfold D; omega)).symm
  have small : (V \ Block.inside g).card = 2 := by
    have u := Finset.card_sdiff_add_card_eq_card (p.toWhole.rem.used.trans l.h.sub)
    rw [p.toWhole.rem.seven] at u
    change V.card + 1 = _ at vd
    omega
  obtain ⟨a,b,na,nb,ne⟩ := p.toWhole.ends
  have pair (i j : ℕ) (u : i ∈ V) (v : j ∈ V) (n : i ∉ Block.inside g)
      (m : j ∉ Block.inside g) (ij : i ≠ j) : ({i,j} : Pts) = V \ Block.inside g :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff,u,v,n,m])
      (by rw [small,Finset.card_pair ij])
  have pair1 := pair y z l.hx l.hy p.ox p.oy k.yz
  have pair2 := pair _ _ (l.h.sub a) (l.h.sub b) na nb ne
  refine ⟨t,g,p.inj,full,?_,pair1.trans pair2.symm⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have all : ∀ i : Fin 9, i = 1 ∨ i = 2 ∨ i ∈ Block.interior := by decide +kernel
    rcases all i with rfl|rfl|ii
    · exact l.h.sub a
    · exact l.h.sub b
    exact l.h.sub (p.toWhole.rem.used (Finset.mem_image_of_mem g ii))
  rw [Finset.card_image_of_injective _ p.inj,Finset.card_univ,Fintype.card_fin]
  omega

end Descent.Forward
