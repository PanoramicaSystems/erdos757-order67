import Pattern
import Terminal

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}

structure ArmsOff (B R : Fam) (x y z u v a b c d : ℕ) : Prop where
  one : Bud B x u v
  two : Bud (del B {x}) y a b
  three : Bud (del (del B {x}) {y}) z c d
  eq : R = del (del (del B {x}) {y}) {z}

namespace ArmsOff
variable (l : ArmsOff B R x y z u v a b c d)
include l
lemma cover (t : IsTransversal R T) (i : x ∈ T ∨ u ∈ T ∨ v ∈ T)
    (j : y ∈ T ∨ a ∈ T ∨ b ∈ T) (k : z ∈ T ∨ c ∈ T ∨ d ∈ T) : IsTransversal B T := by
  rw [l.eq] at t
  have s := k.elim (through l.three t) (restoreBud l.three t)
  have r' := j.elim (through l.two s) (restoreBud l.two s)
  exact i.elim (through l.one r') (restoreBud l.one r')

lemma avoid (co : ¬ Compatible B x y) (co' : ¬ Compatible B x z) (co'' : ¬ Compatible B y z)
    (cost : τ R + 2 = τ B) (t : Minimum R T) :
    (u ∉ T ∧ v ∉ T) ∧ (a ∉ T ∧ b ∉ T) ∧ (c ∉ T ∧ d ∉ T) := by
  have fill (p q : ℕ) (n : ¬ Compatible B p q)
      (h : IsTransversal B (insert p (insert q T))) : False := by
    have := Finset.card_insert_le p (insert q T)
    have := Finset.card_insert_le q T
    have := t.2
    exact n ⟨_,opt h (by omega),by simp,by simp⟩
  have add (p q : ℕ) : IsTransversal R (insert p (insert q T)) :=
    more t.1 ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
  refine ⟨not_or.mp (fun h => fill y z co'' ?_),not_or.mp (fun h => fill x z co' ?_),not_or.mp (fun h => fill x y co ?_)⟩
  · exact l.cover (add y z) (Or.inr (h.imp (fun v => by simp [v]) (fun v => by simp [v])))
      (by simp) (by simp)
  · exact l.cover (add x z) (by simp) (Or.inr (h.imp (fun v => by simp [v]) (fun v => by simp [v])))
      (by simp)
  exact l.cover (add x y) (by simp) (by simp)
    (Or.inr (h.imp (fun v => by simp [v]) (fun v => by simp [v])))

lemma lower (co : ¬ Compatible B x y) (q : InQ R) : τ B ≤ τ R + 2 := by
  obtain ⟨T,t,c⟩ := q.clean.opt
  have a := more t (show T ⊆ insert x (insert y (insert z T)) from
    ((Finset.subset_insert ..).trans (Finset.subset_insert ..)).trans (Finset.subset_insert ..))
  have b := l.cover a (by simp) (by simp) (by simp)
  by_contra! hi
  have := Finset.card_insert_le x (insert y (insert z T))
  have := Finset.card_insert_le y (insert z T)
  have := Finset.card_insert_le z T
  exact co ⟨_,opt b (by omega),by simp,by simp⟩

lemma obstruction (cost : τ R + 2 = τ B) : Obstruct R u v a b c d := by
  intro T h i j k
  rw [cost]
  exact tau_le (l.cover h (Or.inr i) (Or.inr j) (Or.inr k))
end ArmsOff

lemma apartSub (h : Apart E a b) (s : F ⊆ E) : Apart F a b := fun e he => h e (s he)

variable [laws : Laws]
include laws

lemma Oriented.residual (o : Oriented H A B x y z) :
    ∃ (R : Fam) (u v a b c d : ℕ), (verts H).card = (verts R).card + 7 ∧ Pattern R u v a b c d := by
  have k := o.toCut
  have := k.vc
  have := o.seven
  have := k.big
  have big : 10 < (verts B).card := by omega
  have g := o.gaps.2
  obtain ⟨u,v,p⟩ := bud k.qb (o.terminal big)
  obtain ⟨a,b,j⟩ := bud k.qb (o.rot.terminal big)
  obtain ⟨c,d,l⟩ := bud k.qb (o.rot.rot.terminal big)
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
  refine ⟨R,u,v,a,b,c,d,by omega,⟨qr,Finset.Subset.refl _,by omega⟩,gr,by omega,
    ⟨old _ p.va p.xa.symm yu.symm zu.symm,old _ p.vb p.xb.symm yv.symm zv.symm,
      p.ab,apartSub (p.apart k.qb) ((del_subset M {z}).trans (del_subset D {y})),?_,?_⟩,
    ⟨old _ j.va xa.symm j.xa.symm za.symm,old _ j.vb xb.symm j.xb.symm zb.symm,
      j.ab,apartSub (j'.apart qd) (del_subset M {z}),?_,?_⟩,
    ⟨old _ l.va xc.symm yc.symm l.xa.symm,old _ l.vb xd.symm yd.symm l.xb.symm,
      l.ab,l''.apart qm,?_,?_⟩,off.obstruction e⟩
  all_goals rintro ⟨T,t,w⟩; have b' := deny t; clear * - b' w; tauto

