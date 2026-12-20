import FiveTest
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

structure Stage (R D N : Fam) (u v a b c d x y s : ℕ) : Prop where
  pat : Pattern R u v a b c d
  bud : Bud R u x y
  br : Branch R D N {u,v,a,b,c,d} u x s
  five : Five N v a b c d

variable [laws : Laws]
include laws

lemma Pattern.stage (p : Pattern R u v a b c d) (b' : Bud R u x y) :
    ∃ s, Stage R (del R {u}) (del (del R {u}) {x}) u v a b c d x y s := by
  have nd := p.distinct
  have sz : ({u,v,a,b,c,d} : Pts).card = 6 := by simpa using List.toFinset_card_of_nodup nd
  obtain ⟨s,l⟩ := p.field.branch (by omega) (show u ∈ ({u,v,a,b,c,d} : Pts) by simp)
    b'.edge (by simp) (by simp) b'.xa.symm
  simp [List.nodup_cons] at nd
  have sub : ({v,a,b,c,d} : Pts) ⊆ ({u,v,a,b,c,d} : Pts).erase u := by
    intro i hi
    simp at hi ⊢
    grind
  have t' := l.sub.trans (del_subset R {u})
  exact ⟨_,p,b',l,by simp [List.nodup_cons]; grind,fun _ hi => l.live _ (sub hi),
    fun _ hi => l.bad _ (sub hi),apartSub p.three.ap t',apartSub p.two.ap t'⟩

namespace Stage
variable (p : Stage R D N u v a b c d x y s)
include p

omit laws in
lemma restoreX (t' : IsTransversal N T) : IsTransversal R (insert x T) := by
  have q := p.br.lift t'
  rw [p.br.lower.eq] at q
  exact restoreBud p.bud q (Or.inl (Finset.mem_insert_self ..))

omit laws in
lemma restoreU (t' : IsTransversal D T) : IsTransversal R (insert u T) := by
  rw [p.br.lower.eq] at t'
  exact restore t'

omit laws in
lemma dsub : D ⊆ R := by rw [p.br.lower.eq]; exact del_subset ..

omit laws in
lemma deny (t' : IsTransversal N T) (ct : T.card ≤ τ N + 1) (vt : v ∈ T) (at' : a ∈ T)
    (hit' : c ∈ T ∨ d ∈ T) : False := by
  have := p.pat.obs _ (p.restoreX t') (Or.inr (Finset.mem_insert_of_mem vt))
    (Or.inl (Finset.mem_insert_of_mem at')) (hit'.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
  have := Finset.card_insert_le x T
  have := p.br.cost
  omega

lemma order : 23 ≤ (verts N).card := by
  have := p.pat.largeOrder
  have := p.br.vc
  omega

lemma alternatives : deg D x = 1 ∨
    (deg D x = 2 ∧ s = 8 ∧ (verts N).card = N.card + 3 ∧ ∃ t g, Whole N t g) := by
  obtain ⟨b',test⟩ := fiveTest p.five p.br.h (by have := p.order; omega) (fun _ => p.deny)
  have := p.br.slack
  have := pos p.br.vx
  have := p.br.gap
  by_cases d' : deg D x = 1
  · exact Or.inl d'
  exact Or.inr ⟨by omega,by omega,by omega,test (by omega) (by omega)⟩
end Stage

structure Stripped (R D N M : Fam) (u v a b c d x y : ℕ) (t : Fin 3) (g : Fin 9 → ℕ) : Prop where
  st : Stage R D N u v a b c d x y 8
  dx : deg D x = 2
  whole : Whole N t g
  eq : M = del N (Block.inside g)
  h : State M (verts M) 8
  gap : (verts M).card = M.card + 2
  vc : (verts M).card + 9 = (verts R).card
  cost : τ M + 4 = τ R
  five : Five M v a b c d
  out : ∀ i ∈ ({v,a,b,c,d} : Pts), i ∉ verts (Block.edges g t)

lemma Stage.strip (p : Stage R D N u v a b c d x y 8) (dx : deg D x = 2)
    (gap : (verts N).card = N.card + 3) (w' : Whole N t g) :
    Stripped R D N (del N (Block.inside g)) u v a b c d x y t g := by
  obtain ⟨h,cost,vc⟩ := w'.strip p.br.h (by decide)
  have := p.order
  have := w'.count
  have := p.br.cost
  have := p.br.vc
  have full := peel_support h.q h.sub (by omega) (by omega)
  have live : ∀ i ∈ ({v,a,b,c,d} : Pts), deg (del N (Block.inside g)) i = 1 ∧
      i ∉ verts (Block.edges g t) := by
    intro i hi
    have d' := p.five.live i hi
    exact w'.stillLeaf d' (by rw [full]; exact Finset.mem_sdiff.mpr ⟨p.five.sub hi,w'.leaf d'⟩)
  have sub := del_subset N (Block.inside g)
  exact ⟨p,dx,w',rfl,by rw [full]; exact h,by rw [full]; omega,by rw [full]; omega,by omega,
    ⟨p.five.nd,fun i hi => (live i hi).1,fun i hi => w'.inheritForced p.br.h (by decide)
      (p.five.bad i hi),apartSub p.five.cd sub,apartSub p.five.ab sub⟩,fun i hi => (live i hi).2⟩

