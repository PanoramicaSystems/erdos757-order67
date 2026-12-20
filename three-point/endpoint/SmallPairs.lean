import OrderFree

/-! The distinctness and peeling proofs from Pattern and Residual.
Remove the unused order field. Supply the three leaf equations explicitly
at order ten. They are discharged by a local case split in the application. -/
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}

structure SixPoints (R : Fam) (u v a b c d : ℕ) : Prop where
  h : State R (verts R) 8
  gap : (verts R).card = R.card + 2
  one : Ban R u v
  two : Ban R a b
  three : Ban R c d
  obs : Obstruct R u v a b c d
namespace SixPoints
variable (p : SixPoints R u v a b c d)
include p
lemma flip : SixPoints R v u a b c d :=
  ⟨p.h,p.gap,p.one.swap,p.two,p.three,fun T h i => p.obs T h i.symm⟩
lemma flip2 : SixPoints R u v b a c d :=
  ⟨p.h,p.gap,p.one,p.two.swap,p.three,fun T h i j => p.obs T h i j.symm⟩
lemma rot : SixPoints R a b c d u v :=
  ⟨p.h,p.gap,p.two,p.three,p.one,fun T h i j k => p.obs T h k i j⟩
lemma perm : SixPoints R u v c d a b :=
  ⟨p.h,p.gap,p.one,p.three,p.two,fun T h i j k => p.obs T h i k j⟩
lemma supported : ({u,v,a,b,c,d} : Pts) ⊆ verts R := by
  simp [Finset.insert_subset_iff,p.one.hu,p.one.hv,p.two.hu,p.two.hv,p.three.hu,p.three.hv]

lemma forced : ∀ i ∈ ({u,v,a,b,c,d} : Pts), Forced R i := by
  intro i h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.one.fu
  · exact p.one.fv
  · exact p.two.fu
  · exact p.two.fv
  · exact p.three.fu
  · exact p.three.fv

lemma avoid (T : Pts) (h : Minimum R T) : Disjoint T {u,v,a,b,c,d} :=
  Finset.disjoint_left.mpr fun _ a' b' => p.forced _ b' ⟨T,h,a'⟩

lemma obstruction (T : Pts) (t : IsTransversal R T) (e : T.card = τ R + 1)
    (i : u ∈ T ∨ v ∈ T) (j : a ∈ T ∨ b ∈ T) (k : c ∈ T ∨ d ∈ T) : False := by
  have := p.obs T t i j k
  omega

lemma cost : τ (del R {u}) = τ R := noSave p.h.q p.one.fu
lemma test (T : Pts) (t : Minimum (del R {u}) T) (i : a ∈ T ∨ b ∈ T) (j : c ∈ T ∨ d ∈ T) : False := by
  have := p.obs _ (restore t.1) (Or.inl (Finset.mem_insert_self ..))
    (i.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
    (j.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
  have := p.cost
  have := t.2
  have := Finset.card_insert_le u T
  omega

variable [laws : Laws]
include laws

lemma disjoint : u ≠ a := by
  rintro rfl
  obtain ⟨m,h,eq⟩ := p.h.delete p.one.hu
  have := p.cost
  have bad (i : ℕ) (hi : i = c ∨ i = d) : i ≠ u ∧ Forced (del R {u}) i := by
    have deny (T : Pts) (t : Minimum (del R {u}) T) (m : i ∈ insert u T) : False := by
      have k : c ∈ insert u T ∨ d ∈ insert u T := hi.elim
        (fun e => Or.inl (e ▸ m)) (fun e => Or.inr (e ▸ m))
      have := p.obs _ (restore t.1) (Or.inl (Finset.mem_insert_self ..))
        (Or.inl (Finset.mem_insert_self ..)) k
      have := t.2
      have := Finset.card_insert_le u T
      omega
    constructor
    · rintro rfl
      obtain ⟨T,t⟩ := h.q.clean.opt
      exact deny _ t (Finset.mem_insert_self ..)
    rintro ⟨T,t,it⟩
    exact deny _ t (Finset.mem_insert_of_mem it)
  obtain ⟨cu,fc⟩ := bad c (Or.inl rfl)
  obtain ⟨du,fd⟩ := bad d (Or.inr rfl)
  have := h.two (Finset.mem_erase.mpr ⟨cu,p.three.hu⟩) (Finset.mem_erase.mpr ⟨du,p.three.hv⟩)
    p.three.ne fc fd
  omega

lemma distinct : [u,v,a,b,c,d].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
  have := p.one.ne
  have := p.two.ne
  have := p.three.ne
  have := p.disjoint
  have := p.flip.disjoint
  have := p.flip2.disjoint
  have := p.flip.flip2.disjoint
  have := p.perm.disjoint
  have := p.flip.perm.disjoint
  have := p.perm.flip2.disjoint
  have := p.flip.perm.flip2.disjoint
  have := p.rot.disjoint
  have := p.rot.flip.disjoint
  have := p.rot.flip2.disjoint
  have := p.rot.flip.flip2.disjoint
  grind
end SixPoints

variable [laws : Laws]
include laws

lemma Factored.peelAtTen (o : Factored H A B x y z)
    (ten : (verts B).card = 10) (dx : deg B x = 1) (dy : deg B y = 1) (dz : deg B z = 1) :
    ∃ (R : Fam) (u v a b c d : ℕ), (verts H).card = (verts R).card + 7 ∧ SixPoints R u v a b c d := by
  have k := o.toTriad
  have := k.vc
  have := o.seven
  have g := o.gaps.2
  obtain ⟨u,v,p⟩ := bud k.qb dx
  obtain ⟨a,b,j⟩ := bud k.qb dy
  obtain ⟨c,d,l⟩ := bud k.qb dz
  let D := del B {x}
  let M := del D {y}
  let R := del M {z}
  have qd : InQ D := k.qb.mono (del_subset B {x})
  have qm : InQ M := qd.mono (del_subset D {y})
  have qr : InQ R := qm.mono (del_subset M {z})
  obtain ⟨vd,cd,gd⟩ := peelOne k.qb g (by omega) p.deg1
  change (verts D).card + 1 = (verts B).card at cd
  have j' := j.survive k.qb g (by omega) p.deg1 k.xy.symm
  have l' : Bud D z c d := l.survive k.qb g (by omega) p.deg1 k.xz.symm
  obtain ⟨vm,cm,gm⟩ := peelOne qd gd (by omega) j'.deg1
  change (verts M).card + 1 = (verts D).card at cm
  have l'' := l'.survive qd gd (by omega) j'.deg1 k.yz.symm
  obtain ⟨vr,cr,gr⟩ := peelOne qm gm (by omega) l''.deg1
  have off : ArmsOff B R x y z u v a b c d := ⟨p,j',l'',rfl⟩
  have cost := off.lower o.incompat qr
  change (verts R).card = R.card + 2 at gr
  change (verts R).card + 1 = (verts M).card at cr
  have := Laws.bound qr
  have := o.right.eq
  have e : τ R + 2 = τ B := by omega
  have old : ∀ i ∈ verts B, i ≠ x → i ≠ y → i ≠ z → i ∈ verts R := by
    intro i hi ix iy iz
    change verts R = (verts M).erase z at vr
    change verts M = (verts D).erase y at vm
    rw [vr,vm,vd]
    exact Finset.mem_erase.mpr ⟨iz,Finset.mem_erase.mpr ⟨iy,Finset.mem_erase.mpr ⟨ix,hi⟩⟩⟩
  obtain ⟨yu,yv⟩ := p.notOther k.qb g (by omega) j.deg1 k.xy
  obtain ⟨zu,zv⟩ := p.notOther k.qb g (by omega) l.deg1 k.xz
  obtain ⟨xa,xb⟩ := j.notOther k.qb g (by omega) p.deg1 k.xy.symm
  obtain ⟨za,zb⟩ := j.notOther k.qb g (by omega) l.deg1 k.yz
  obtain ⟨xc,xd⟩ := l.notOther k.qb g (by omega) p.deg1 k.xz.symm
  obtain ⟨yc,yd⟩ := l.notOther k.qb g (by omega) j.deg1 k.yz.symm
  have deny := fun {T} (h : Minimum R T) =>
    off.avoid o.incompat o.flip.incompat o.rot.incompat e h
  refine ⟨R,u,v,a,b,c,d,by omega,⟨qr,Finset.Subset.refl _,by omega⟩,gr,
    ⟨old _ p.va p.xa.symm yu.symm zu.symm,old _ p.vb p.xb.symm yv.symm zv.symm,
      p.ab,apartSub (p.apart k.qb) ((del_subset M {z}).trans (del_subset D {y})),?_,?_⟩,
    ⟨old _ j.va xa.symm j.xa.symm za.symm,old _ j.vb xb.symm j.xb.symm zb.symm,
      j.ab,apartSub (j'.apart qd) (del_subset M {z}),?_,?_⟩,
    ⟨old _ l.va xc.symm yc.symm l.xa.symm,old _ l.vb xd.symm yd.symm l.xb.symm,
      l.ab,l''.apart qm,?_,?_⟩,off.obstruction e⟩
  all_goals rintro ⟨T,t,w⟩; have b' := deny t; clear * - b' w; tauto

end Descent.Forward
