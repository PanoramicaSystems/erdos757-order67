import Whole

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

lemma fresh (V : Pts) : ∃ u, u ∉ V := by
  refine ⟨V.sup id + 1,fun h => ?_⟩
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)

lemma newTriple (sub : verts E ⊆ V) (f : a ∉ V) : ({a,x,y} : Pts) ∉ E :=
  fun h => f (sub (subset_verts h (by simp)))

lemma plusDeg (n : e ∉ E) (x : ℕ) :
    deg (insert e E) x = deg E x + if x ∈ e then 1 else 0 := by
  unfold deg
  rw [Finset.filter_insert]
  by_cases a : x ∈ e
  · simp [a,Finset.card_insert_of_notMem, n]
  simp [a]

lemma leafAdded (f : a ∉ verts E) : deg (insert {a,x,y} E) a = 1 := by
  rw [plusDeg (newTriple (Finset.Subset.refl _) f),zeroDeg f]
  simp

lemma tripleGround (sub : verts E ⊆ V) (hx : x ∈ V) (hy : y ∈ V) :
    verts (insert {a,x,y} E) ⊆ insert a V := by
  intro u hu
  obtain ⟨e,he,ue⟩ := mem_verts.mp hu
  rcases Finset.mem_insert.mp he with rfl|he
  · simp only [Finset.mem_insert,Finset.mem_singleton] at ue
    rcases ue with rfl|rfl|rfl <;> simp_all only [Finset.mem_insert,true_or,or_true,eq_self]
  exact Finset.mem_insert_of_mem (sub (subset_verts he ue))

lemma armCost (q : InQ (insert {a,x,y} E)) (fa : a ∉ verts E)
    (fx : Forced E x) (fy : Forced E y) :
    τ (insert {a,x,y} E) = τ E + 1 := by
  have h := q.clean.mono (Finset.subset_insert ({a,x,y} : Pts) E)
  apply (tau_ins (Finset.insert_nonempty ..) h).antisymm
  by_contra! b
  obtain ⟨T,t,ct⟩ := q.clean.opt
  have m := opt (t.mono (Finset.subset_insert ({a,x,y} : Pts) E)) (by omega)
  have ha : a ∈ T ∨ x ∈ T ∨ y ∈ T := by
    obtain ⟨u,hu⟩ := t _ (Finset.mem_insert_self ..)
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl <;> simp [j]
  rcases ha with a'|b'|c'
  · exact fa (m.sub a')
  · exact fx ⟨_,m,b'⟩
  exact fy ⟨_,m,c'⟩

variable [laws : Laws]
include laws

lemma State.add (h : State E V s) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (ap : Apart E x y) (f : a ∉ V) :
    ∃ r, State (insert {a,x,y} E) (insert a V) r ∧
      r + 9 * τ (insert {a,x,y} E) = s + 4 + 9 * τ E ∧
      (insert a V).card = V.card + 1 ∧ (insert ({a,x,y} : Pts) E).card = E.card + 1 ∧
      deg (insert {a,x,y} E) a = 1 := by
  have fa : a ∉ verts E := fun u => f (h.sub u)
  have q := leafQ h.q fa (fun e => f (e.symm ▸ hx)) (fun e => f (e.symm ▸ hy)) ne ap
  obtain ⟨r,u⟩ := state q (tripleGround h.sub hx hy)
  have vc := Finset.card_insert_of_notMem f
  have mc := Finset.card_insert_of_notMem (newTriple (x := x) (y := y) h.sub f)
  exact ⟨r,u,by have := h.eq; have := u.eq; omega,vc,mc,leafAdded fa⟩

lemma State.paired (h : State E V 6) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (fx : Forced E x) (fy : Forced E y) (gap : E.card + 3 ≤ V.card)
    (conn : ∀ a ∉ V, Joined (insert {a,x,y} E)) :
    ∃ t g, Whole E t g ∧ x ∉ Block.inside g ∧ y ∉ Block.inside g := by
  obtain ⟨a,f⟩ := fresh V
  obtain ⟨r,u,c,vc,mc,leaf⟩ := h.add hx hy ne (h.apart hx hy ne fx fy) f
  have := armCost u.q (fun k => f (h.sub k)) fx fy
  obtain rfl : r = 1 := by omega
  obtain ⟨t,g,ig,b,eq⟩ := connected_intact Laws.bound Laws.four u.q u.sub (conn a f)
    (by omega) ⟨_,leaf⟩ u.eq.le
  have p : Whole (insert {a,x,y} E) t g := ⟨ig,b,eq⟩
  have d := p.leafAway u leaf (Finset.mem_insert_self ..) (Finset.mem_insert_self ..)
  refine ⟨t,g,p.ofSub (Finset.subset_insert ..) ?_,Finset.disjoint_left.mp d (by simp),
    Finset.disjoint_left.mp d (by simp)⟩
  intro e he
  exact (Finset.mem_insert.mp (b he)).resolve_left fun e' =>
    (mem_inc.mp (p.rem.contact he)).2 (e'.symm ▸ d)

