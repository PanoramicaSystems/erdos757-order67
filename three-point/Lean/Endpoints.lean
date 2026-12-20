import PeelTest
import SixTest

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}
variable {P Q : Pts}
variable [laws : Laws]
include laws

lemma Pairs.strip (p : Pairs E V a b c d) (h : State E V 3) (w' : Whole E t g)
    (oa : a ∉ Block.inside g) (ob : b ∉ Block.inside g) (oc : c ∉ Block.inside g)
    (od : d ∉ Block.inside g) : Pairs (del E (Block.inside g)) (V \ Block.inside g) a b c d := by
  refine ⟨Finset.mem_sdiff.mpr ⟨p.ha,oa⟩,Finset.mem_sdiff.mpr ⟨p.hb,ob⟩,
    Finset.mem_sdiff.mpr ⟨p.hc,oc⟩,Finset.mem_sdiff.mpr ⟨p.hd,od⟩,p.nd,
    apartSub p.ab (del_subset ..),apartSub p.cd (del_subset ..),?_⟩
  intro T v' i j
  obtain ⟨U,m',sub,c'⟩ := w'.lift v'.1
  have := v'.2
  have := (w'.strip h (by decide)).2.1
  exact p.clash _ (opt m' (by omega)) (i.imp (@sub a) (@sub b)) (j.imp (@sub c) (@sub d))

namespace Pattern
variable (p : Pattern R u v a b c d)
include p

lemma pairs : Pairs (del R {u}) ((verts R).erase u) a b c d := by
  have nd := p.distinct
  simp [List.nodup_cons] at nd
  refine ⟨Finset.mem_erase.mpr ⟨by grind,p.two.hu⟩,Finset.mem_erase.mpr ⟨by grind,p.two.hv⟩,
    Finset.mem_erase.mpr ⟨by grind,p.three.hu⟩,Finset.mem_erase.mpr ⟨by grind,p.three.hv⟩,
    by simp [List.nodup_cons]; grind,apartSub p.two.ap (del_subset ..),
    apartSub p.three.ap (del_subset ..),p.test⟩

lemma inhibit (w' : Whole (del R {u}) t g) (d' : Duo R u P Q)
    (h : State (del R {u}) ((verts R).erase u) 3) (r' : Helpful g t P Q x) :
    Inhibit (del (del R {u}) (Block.inside g)) a b c d x := by
  intro T m' xt
  obtain ⟨U,v',sub,sz⟩ := d'.help w' r' m'.1 xt
  have := m'.2
  have := (w'.strip h (by decide)).2.1
  have := p.cost
  have n := opt v' (by omega)
  exact ⟨fun h' => p.two.fu ⟨_,n,sub h'⟩,fun h' => p.two.fv ⟨_,n,sub h'⟩,
    fun h' => p.three.fu ⟨_,n,sub h'⟩,fun h' => p.three.fv ⟨_,n,sub h'⟩⟩

lemma killTwo (d' : Duo R u P Q) (h : State (del R {u}) ((verts R).erase u) 3)
    (w' : Whole (del R {u}) t g)
    (oa : a ∉ Block.inside g) (ob : b ∉ Block.inside g) (oc : c ∉ Block.inside g)
    (od : d ∉ Block.inside g) : False := by
  have touch : ¬ Disjoint (P ∪ Q) (Block.inside g) := fun m => p.noIntact (d'.miss w' m)
  obtain ⟨i,j,ne,hi,hj⟩ := d'.contacts w' touch
  have pi := d'.helpfulGround w' hi
  have pj := d'.helpfulGround w' hj
  have s' := (w'.strip h (by decide)).1
  have pr := p.pairs.strip h w' oa ob oc od
  have bi := p.inhibit w' d' h hi
  have bj := p.inhibit w' d' h hj
  exact sixImpossible s' pr pi pj ne bi bj

lemma leaf : deg R u = 1 := by
  obtain ⟨s',h,eq⟩ := p.h.delete p.one.hu
  have := p.cost
  obtain ⟨i,j,k,l,r',fr,nd,b',bd,pr,l',vc,mc⟩ := test4Build h p.pairs
  have := pos p.one.hu
  by_contra n
  have d' : deg R u = 2 := by omega
  obtain rfl : s' = 3 := by omega
  obtain rfl : r' = 1 := by omega
  have := Finset.card_erase_add_one p.one.hu
  have := delCount R u
  have := p.gap
  have := p.size
  have gap : ((verts R).erase u).card = (del R {u}).card + 3 := by omega
  obtain ⟨t,g,w'⟩ := b'.whole (by omega) l'
  obtain ⟨w0,oa,ob,oc,od⟩ := test4Off p.pairs h.sub fr nd b'.q (by omega) gap w'
  obtain ⟨P,Q,two⟩ := duo p.h.q d'
  exact p.killTwo two h w0 oa ob oc od

lemma leaves : ∀ i ∈ ({u,v,a,b,c,d} : Pts), deg R i = 1 := by
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p.leaf
  · exact p.flip.leaf
  · exact p.rot.leaf
  · exact p.rot.flip.leaf
  · exact p.rot.rot.leaf
  · exact p.rot.rot.flip.leaf

