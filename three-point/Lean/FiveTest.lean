import CrownTest

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {i j k l m n : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

structure Five (N : Fam) (v a b c d : ℕ) : Prop where
  nd : [v,a,b,c,d].Nodup
  live : ∀ i ∈ ({v,a,b,c,d} : Pts), deg N i = 1
  bad : ∀ i ∈ ({v,a,b,c,d} : Pts), Forced N i
  cd : Apart N c d
  ab : Apart N a b

lemma Five.sub (p : Five N v a b c d) : ({v,a,b,c,d} : Pts) ⊆ verts N :=
  fun _ h => supp (by rw [p.live _ h]; decide)

variable [laws : Laws]
include laws

lemma fiveTest (p : Five N v a b c d) (h : State N (verts N) s) (sz : 10 ≤ (verts N).card)
    (block : ∀ T : Pts, IsTransversal N T → T.card ≤ τ N + 1 → v ∈ T → a ∈ T →
      (c ∈ T ∨ d ∈ T) → False) :
    8 ≤ s ∧ (s = 8 → (verts N).card = N.card + 3 → ∃ t g, Whole N t g) := by
  obtain ⟨l,f⟩ := fresh (verts N)
  have nd := p.nd
  have lf : l ∉ ({v,a,b,c,d} : Pts) := fun u' => f (p.sub u')
  simp [List.nodup_cons] at nd lf
  have hc := p.sub (show c ∈ ({v,a,b,c,d} : Pts) by simp)
  have hd := p.sub (show d ∈ ({v,a,b,c,d} : Pts) by simp)
  obtain ⟨r',u',eq,vc,mc,dl⟩ := h.add hc hd (by grind) p.cd f
  let E := insert {l,c,d} N
  have cost : τ E = τ N + 1 := armCost u'.q f (p.bad c (by simp)) (p.bad d (by simp))
  have inc (i : ℕ) (hi : i ∈ ({v,a} : Pts)) : ¬ Compatible E i l := by
    rintro ⟨T,t,it,lt⟩
    have n := oldMin t cost f lt
    have ne : i ≠ l := by simp at hi; grind
    exact p.bad i (by simp at hi; rcases hi with rfl|rfl <;> simp)
      ⟨_,n,Finset.mem_erase.mpr ⟨ne,it⟩⟩
  have va : ¬ Compatible E v a := by
    rintro ⟨T,t,vt,at'⟩
    have n : l ∉ T := fun h' => inc v (by simp) ⟨_,t,vt,h'⟩
    have hit' := hit3 t.1 (x := l) (y := c) (z := d) (Finset.mem_insert_self ..)
    exact block T (t.1.mono (Finset.subset_insert ..)) (t.2.trans cost).le vt at' (hit'.resolve_left n)
  have opp : ({v,a,l} : Pts) ∉ E := by
    intro m
    rcases Finset.mem_insert.mp m with eq'|e
    · have : v ∈ ({l,c,d} : Pts) := eq' ▸ (show v ∈ ({v,a,l} : Pts) by simp)
      simp at this; grind
    exact f (subset_verts e (by simp))
  have live (i : ℕ) (hi : i ∈ ({v,a,b} : Pts)) : deg E i = 1 := by
    have old := p.live i (by simp at hi; rcases hi with rfl|rfl|rfl <;> simp)
    have out : i ∉ ({l,c,d} : Pts) := by simp at hi ⊢; grind
    unfold E
    rw [plusDeg (newTriple (Finset.Subset.refl _) f),old,ite_eq_right out]
  have low : ∀ i ∈ ({v,a,l} : Pts), deg E i ≤ 1 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (live _ (by simp)).le
    · exact (live _ (by simp)).le
    exact dl.le
  have vx : v ∈ insert l (verts N) := Finset.mem_insert_of_mem (p.sub (show v ∈ ({v,a,b,c,d} : Pts) by simp))
  have ax : a ∈ insert l (verts N) := Finset.mem_insert_of_mem (p.sub (show a ∈ ({v,a,b,c,d} : Pts) by simp))
  obtain ⟨lo,w'⟩ := crownTest u' vx ax (Finset.mem_insert_self ..)
    (by simp [List.nodup_cons]; grind) (live b (by simp)) low opp va (inc v (by simp)) (inc a (by simp))
  unfold E at cost
  refine ⟨by omega,?_⟩
  intro n8 gap
  obtain ⟨t,g,b'⟩ := w' (by omega) (by omega)
  exact ⟨_,_,(peelBlock u'.q h.sub f hc hd sz gap b').1⟩

