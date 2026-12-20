import Locked
import Crown
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

lemma Cut.off (k : Cut H A B x y z) (sub : V ⊆ verts A)
    (u : x ∉ V) (v : y ∉ V) (w' : z ∉ V) : Disjoint (verts B) V := by
  apply Finset.disjoint_left.mpr
  intro i ib iv
  have h := Finset.mem_inter.mpr ⟨sub iv,ib⟩
  rw [k.inter] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  grind

variable [laws : Laws]
include laws

/-- The component away from the added leaf can only reach the host
through w and z. The original two-point cut theorem rules this out. -/
lemma Cut.fourJoined (k : Cut H A B x y z) (_he : ({x,y,w} : Pts) ∈ A) (a : ℕ) :
    Joined (insert {a,x,y} (A.erase {x,y,w})) := by
  by_contra bad
  obtain ⟨F,sub,n,out,closed⟩ := isolate bad (Finset.mem_insert_self ..)
  have fb : F ⊆ A.erase {x,y,w} := fun _ hf =>
    (Finset.mem_insert.mp (sub hf)).resolve_left (fun h => out (h ▸ hf))
  have nx : x ∉ verts F := fun h => out (closed _ (Finset.mem_insert_self ..) x (by simp) h)
  have ny : y ∉ verts F := fun h => out (closed _ (Finset.mem_insert_self ..) y (by simp) h)
  apply k.bridge (a := w) (b := z) (fb.trans (Finset.erase_subset ..)) n
  intro i hi m
  rcases m with u|u
  · simp only [Finset.mem_insert,Finset.mem_singleton] at u
    grind
  obtain ⟨e,ee,ie⟩ := mem_verts.mp u
  obtain ⟨ea,nf⟩ := Finset.mem_sdiff.mp ee
  by_cases h : e = {x,y,w}
  · rw [h] at ie
    simp only [Finset.mem_insert,Finset.mem_singleton] at ie
    grind
  exact (nf (closed e (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,ea⟩)) i ie hi)).elim

lemma Oriented.apart (o : Oriented H A B x y z) : Apart A x y := by
  intro e he hx hy
  have k := o.toCut
  obtain ⟨w,xw,yw,rfl⟩ := third k.qa he hx hy k.xy
  let D := A.erase {x,y,w}
  have sub : D ⊆ A := Finset.erase_subset .. 
  obtain ⟨cost,fx⟩ := absent k.qa o.fx he hx
  have fy := (absent k.qa o.fy he hy).2
  have mc : D.card + 1 = A.card := Finset.card_erase_add_one he
  have gap := o.gaps.1
  have l : Lock D (verts A) x y :=
    ⟨⟨k.qa.mono sub,verts_mono sub,by have := o.left.eq; change τ D = τ A at cost; omega⟩,
    k.ax,k.ay,k.xy,fx,fy⟩
  have bad : ¬ Compatible D z w := by
    rintro ⟨T,t,zt,wt⟩
    have b := addCover t.1 (hit (show w ∈ ({x,y,w} : Pts) by simp) wt)
    unfold D at b
    rw [Finset.insert_erase he] at b
    exact o.fz ⟨_,⟨b,t.2.trans cost⟩,zt⟩
  obtain ⟨t,g,p⟩ := l.openBlock (by omega) (fun a _ => k.fourJoined he a)
  have ps := p.toWhole.rem.used.trans (verts_mono sub)
  have zi : z ∈ Block.inside g := by
    by_contra nz
    have d := k.off ps p.ox p.oy nz
    apply k.tight.block (f := {x,y,w}) p.toWhole (sub.trans k.subA)
    intro f hf nf meet
    rw [k.eq] at hf
    rcases Finset.mem_union.mp hf with ha|hb
    · by_contra ne
      exact nf (Finset.mem_erase.mpr ⟨ne,ha⟩)
    exact (meet (d.mono_left (subset_verts hb))).elim
  have wi : w ∈ Block.inside g := by
    by_contra nw
    have hw := subset_verts he (show w ∈ ({x,y,w} : Pts) by simp)
    exact bad (p.mix zi (p.rest.other (Finset.mem_sdiff.mpr ⟨hw,nw⟩) xw yw))
  rcases p.dichotomy with both|ports
  · exact bad (p.bothIn zi wi both)
  let R := del D (Block.inside g)
  have n : R.Nonempty := by
    have := (p.toWhole.strip l.h (by decide)).2.2
    have := p.toWhole.count
    have u := p.rest.h.eq
    by_contra hn
    have eq : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change 3 * _ + R.card = 9 * τ R + 6 at u
    rw [eq,tau_empty,Finset.card_empty] at u
    omega
  apply k.bridge (a := x) (b := y) ((del_subset ..).trans sub) n
  intro i hi m
  have ni := Finset.disjoint_left.mp (verts_del_disjoint D (Block.inside g)) hi
  rcases m with u|u
  · simp only [Finset.mem_insert,Finset.mem_singleton] at u
    grind
  obtain ⟨f,hf,fi⟩ := mem_verts.mp u
  obtain ⟨ha,nf⟩ := Finset.mem_sdiff.mp hf
  by_cases e : f = {x,y,w}
  · rw [e] at fi
    simp only [Finset.mem_insert,Finset.mem_singleton] at fi
    grind
  have b := (p.toWhole.parts (Finset.mem_erase.mpr ⟨e,ha⟩)).resolve_left nf
  exact ports i (subset_verts b fi) ni
