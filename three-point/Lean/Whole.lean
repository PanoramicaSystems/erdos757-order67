import Boundary
import ConnectedIntact
import Low
import Closing

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

structure Whole (E : Fam) (t : Fin 3) (g : Fin 9 → ℕ) : Prop where
  inj : Function.Injective g
  sub : Block.edges g t ⊆ E
  eq : Inc E (Block.inside g) = Block.edges g t

namespace Whole
variable (p : Whole E t g)
include p
lemma rem : Removable E (Block.edges g t) (Block.inside g) := Block.removable p.inj p.sub
lemma count : (del E (Block.inside g)).card + 6 = E.card := by
  have h := inc_card_add_del E (Block.inside g)
  rw [p.eq,p.rem.six,add_comm] at h
  exact h

lemma ofSub (s : F ⊆ E) (b : Block.edges g t ⊆ F) : Whole F t g := by
  refine ⟨p.inj,b,Finset.Subset.antisymm ?_ (Block.removable p.inj b).contact⟩
  intro e he
  rw [← p.eq]
  exact mem_inc.mpr ⟨s (mem_inc.mp he).1,(mem_inc.mp he).2⟩

lemma on (he : e ∈ E) (hx : x ∈ e) (i : x ∈ Block.inside g) : e ∈ Block.edges g t := by
  rw [← p.eq]
  exact mem_inc.mpr ⟨he,fun d => Finset.disjoint_left.mp d hx i⟩

lemma away (he : e ∈ E) (n : e ∉ Block.edges g t) : Disjoint e (Block.inside g) :=
  Finset.disjoint_left.mpr fun _ u v => n (p.on he u v)

lemma parts (he : e ∈ E) : e ∈ del E (Block.inside g) ∨ e ∈ Block.edges g t := by
  by_cases b : e ∈ Block.edges g t
  · exact Or.inr b
  exact Or.inl (mem_del.mpr ⟨he,p.away he b⟩)

lemma recombine (u : IsTransversal (del E (Block.inside g)) T)
    (v : IsTransversal (Block.edges g t) U) : IsTransversal E (T ∪ U) := by
  apply (u.union v).mono
  intro e he
  exact Finset.mem_union.mpr (p.parts he)

lemma lift (u : IsTransversal (del E (Block.inside g)) T) :
    ∃ U, IsTransversal E U ∧ T ⊆ U ∧ U.card ≤ T.card + 3 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (Block.inside g).card by rw [p.rem.seven]; decide)
  obtain ⟨S,_,sc,st⟩ := p.rem.prescribe x hx
  exact ⟨_,p.recombine u st,Finset.subset_union_left,(Finset.card_union_le ..).trans (by omega)⟩

lemma leaf (h : deg E x = 1) : x ∉ Block.inside g := LeafProof.outside p.inj p.sub h

omit p in
lemma exterior (h : x ∈ verts (Block.edges g t)) (n : x ∉ Block.inside g) :
    x = g 1 ∨ x = g 2 := by
  obtain ⟨e,he,hx⟩ := mem_verts.mp h
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  have q : ∀ i : Fin 9, i ∈ Block.interior ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases q i with a|rfl|rfl
  · exact (n (Finset.mem_image_of_mem g a)).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma ends : g 1 ∈ verts E ∧ g 2 ∈ verts E ∧ g 1 ∉ Block.inside g ∧
    g 2 ∉ Block.inside g ∧ g 1 ≠ g 2 := by
  have m : ∀ t : Fin 3, (1 : Fin 9) ∈ verts (Block.base t) ∧ 2 ∈ verts (Block.base t) := by
    decide +kernel
  have u (i : Fin 9) (h : i ∈ verts (Block.base t)) : g i ∈ verts E := by
    obtain ⟨e,he,ie⟩ := mem_verts.mp h
    exact subset_verts (p.sub (Finset.mem_image_of_mem _ he)) (Finset.mem_image_of_mem _ ie)
  have n (i : Fin 9) (h : i ∉ Block.interior) : g i ∉ Block.inside g := by
    intro q
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp q
    exact h (p.inj eq ▸ hj)
  exact ⟨u _ (m t).1,u _ (m t).2,n _ (by decide),n _ (by decide),p.inj.ne (by decide)⟩

set_option maxRecDepth 5000 in
omit p in
lemma oneOutside (he : e ∈ Block.edges g t) (hx : x ∈ e) (hy : y ∈ e)
    (ne : x ≠ y) (out : x ∉ Block.inside g) : y ∈ Block.inside g := by
  have table : ∀ t, ∀ e ∈ Block.base t, ∀ i ∈ e, ∀ j ∈ e,
      i = j ∨ i ∈ Block.interior ∨ j ∈ Block.interior := by decide +kernel
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  rcases table t f hf i hi j hj with rfl|a|b
  · contradiction
  · exact (out (Finset.mem_image_of_mem g a)).elim
  exact Finset.mem_image_of_mem g b

lemma stillLeaf (leaf' : deg E x = 1) (alive : x ∈ verts (del E (Block.inside g))) :
    deg (del E (Block.inside g)) x = 1 ∧ x ∉ verts (Block.edges g t) := by
  have := pos alive
  have := degSub (del_subset E (Block.inside g)) x
  refine ⟨by omega,?_⟩
  intro a
  obtain ⟨e,he,hx⟩ := mem_verts.mp a
  obtain ⟨f,hf,fx⟩ := mem_verts.mp alive
  obtain ⟨u,_,_,uniq⟩ := LeafProof.unique_edge leaf'
  have eq := (uniq _ (p.sub he) hx).trans (uniq _ (mem_del.mp hf).1 fx).symm
  exact (mem_inc.mp (p.rem.contact he)).2 (eq.symm ▸ (mem_del.mp hf).2)

variable [laws : Laws]
include laws

lemma strip (h : State E V s) (small : s ≤ 8) :
    State (del E (Block.inside g)) (V \ Block.inside g) s ∧
    τ (del E (Block.inside g)) + 3 = τ E ∧ (V \ Block.inside g).card + 7 = V.card := by
  have q := h.q.mono (del_subset E (Block.inside g))
  have sub := LeafProof.ground_del h.sub (Block.inside g)
  have := budget q sub
  have := h.eq
  have := p.count
  have := p.rem.seven
  have := Finset.card_sdiff_add_card_eq_card (p.rem.used.trans h.sub)
  have := LeafProof.drop_three h.q.clean p.rem (by rw [p.eq,p.rem.six]; decide)
  exact ⟨⟨q,sub,by omega⟩,by omega,by omega⟩

lemma inheritForced (h : State E V s) (small : s ≤ 8) (b : Forced E x) :
    Forced (del E (Block.inside g)) x := by
  rintro ⟨T,u,hx⟩
  obtain ⟨U,v,i,c⟩ := p.lift u.1
  have := (p.strip h small).2.1
  have := u.2
  exact b ⟨_,opt v (by omega),i hx⟩

lemma leafAway (h : State E V 1) (leaf' : deg E x = 1) (he : e ∈ E) (hx : x ∈ e) :
    Disjoint e (Block.inside g) := by
  have s := (p.strip h (by decide)).1
  have alive : x ∈ verts (del E (Block.inside g)) := by
    rw [s.full (by decide)]
    exact Finset.mem_sdiff.mpr ⟨h.sub (subset_verts he hx),p.leaf leaf'⟩
  exact p.away he fun b => (p.stillLeaf leaf' alive).2 (subset_verts b hx)
end Whole

variable [laws : Laws]
include laws

lemma State.whole (h : State E V 1) (gap : V.card = E.card + 3) (leaf : deg E x = 1) :
    ∃ t g, Whole E t g := by
  obtain ⟨t,g,hg,hb,hi⟩ := slack_leaf_intact Laws.bound Laws.four h.q h.sub gap ⟨x,leaf⟩ h.eq.le
  exact ⟨t,g,hg,hb,hi⟩

lemma State.bare (h : State E (verts E) 0) : Bare E :=
  tight_bare Laws.bound Laws.four h.q (by have := h.eq; omega)

lemma State.block (h : State H (verts H) 0) (p : Whole E t g) (s : E ⊆ H)
    (extra : ∀ e ∈ H, e ∉ E → ¬ Disjoint e (Block.inside g) → e = f) : False := by
  have sub : Inc H (Block.inside g) ⊆ insert f (Block.edges g t) := by
    intro e he
    obtain ⟨he,hi⟩ := mem_inc.mp he
    by_cases u : e ∈ E
    · apply Finset.mem_insert_of_mem
      rw [← p.eq]
      exact mem_inc.mpr ⟨u,hi⟩
    exact Finset.mem_insert.mpr (Or.inl (extra e he u hi))
  have := Finset.card_le_card sub
  have := Finset.card_insert_le f (Block.edges g t)
  have := p.rem.six
  have := h.bare t g p.inj (p.sub.trans s)
  omega

