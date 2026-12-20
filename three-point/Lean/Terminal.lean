import DuoLinks
import Four
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}
variable {P Q : Pts}

variable [laws : Laws]
include laws

lemma singleContact (d' : Duo B x P Q) (p : Locked (del B {x}) ((verts B).erase x) y z t g)
    (av : Available B x) (touch : ¬ Disjoint P (Block.inside g)) :
    ∀ a ∈ Q, a ∉ Block.inside g → a = y ∨ a = z := by
  intro a ha n
  obtain ⟨b,hb,i⟩ := Finset.not_disjoint_iff.mp touch
  have u : a ∈ ((verts B).erase x) \ Block.inside g :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun e => d'.nq (e ▸ ha),
      subset_verts d'.swap.left (Finset.mem_insert_of_mem ha)⟩,n⟩
  exact p.rest.identify u (fun h => d'.prohibit av hb ha (p.mix i h))

lemma secondContact (d' : Duo B x P Q) (p : Locked (del B {x}) ((verts B).erase x) y z t g)
    (av : Available B x) (touch : ¬ Disjoint P (Block.inside g)) (no : ({x,y,z} : Pts) ∉ B) :
    ¬ Disjoint Q (Block.inside g) := by
  intro dis
  have sub : Q ⊆ {y,z} := by
    intro a ha
    simpa using singleContact d' p av touch a ha (Finset.disjoint_left.mp dis ha)
  have e := Finset.eq_of_subset_of_card_le sub (by rw [d'.swap.size,Finset.card_pair p.ne])
  exact no (e ▸ d'.swap.left)

lemma Oriented.terminal (o : Oriented H A B x y z) (big : 10 < (verts B).card) : deg B x = 1 := by
  have k := o.toCut
  have av := o.right.avail (by decide) k.bx
  obtain ⟨bd,fy,fz⟩ := o.degree
  have := pos k.bx
  by_contra ne
  have dx : deg B x = 2 := by omega
  obtain ⟨P,Q,d'⟩ := duo k.qb dx
  let D := del B {x}
  let V := (verts B).erase x
  obtain ⟨s,h,eq⟩ := o.right.delete k.bx
  have := av.drop k.qb.clean
  obtain rfl : s = 6 := by omega
  have gap := o.gaps.2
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
  have nx : x ∉ Block.inside g := fun u => Finset.notMem_erase _ _ (l.h.sub (p.toWhole.rem.used u))
  have touch : ¬ Disjoint (P ∪ Q) (Block.inside g) := by
    intro dis
    have b := d'.miss p.toWhole dis
    have off := k.swap.off b.rem.used nx p.ox p.oy
    apply k.tight.block (f := ∅) b k.subB
    intro e he nb hi
    rw [k.eq] at he
    exact False.elim <| hi (off.mono_left (subset_verts ((Finset.mem_union.mp he).resolve_right nb)))
  have u : ¬ Disjoint P (Block.inside g) := by
    intro m
    have v : ¬ Disjoint Q (Block.inside g) := fun n => touch (Finset.disjoint_union_left.mpr ⟨m,n⟩)
    exact secondContact d'.swap p av v o.noX m
  have v := secondContact d' p av u o.noX
  rcases p.dichotomy with both|ports
  · obtain ⟨i,ip,ii⟩ := Finset.not_disjoint_iff.mp u
    obtain ⟨j,jq,ji⟩ := Finset.not_disjoint_iff.mp v
    exact d'.prohibit av ip jq (p.bothIn ii ji both)
  let R := del D (Block.inside g)
  have n : R.Nonempty := by
    have ct := p.toWhole.count
    change R.card + 6 = D.card at ct
    change V.card + 1 = _ at vd
    exact Finset.card_pos.mp (by omega)
  apply k.swap.bridge (a := y) (b := z) ((del_subset ..).trans (del_subset ..)) n
  intro i hi m
  have ni := Finset.disjoint_left.mp (verts_del_disjoint D (Block.inside g)) hi
  have ix : i ≠ x := (Finset.mem_erase.mp (l.h.sub (verts_mono (del_subset ..) hi))).1
  rcases m with h'|h'
  · simpa [ix] using h'
  obtain ⟨e,he,ie⟩ := mem_verts.mp h'
  obtain ⟨he,nf⟩ := Finset.mem_sdiff.mp he
  by_cases xe : x ∈ e
  · rcases d'.casesOnEdge he xe with rfl|rfl
    · exact singleContact d'.swap p av v i ((Finset.mem_insert.mp ie).resolve_left ix) ni
    exact singleContact d' p av u i ((Finset.mem_insert.mp ie).resolve_left ix) ni
  have b := (p.toWhole.parts (memD.mpr ⟨he,xe⟩)).resolve_left nf
  exact ports i (subset_verts b ie) ni
