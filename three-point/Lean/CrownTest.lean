import Neighbors

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {i j k l m n : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

lemma leafUnion (d' : deg E x = 1) (n' : x ∉ verts F) : deg (F ∪ E) x = 1 := by
  obtain ⟨e,he,xe,uniq⟩ := LeafProof.unique_edge d'
  apply degreeOne (Finset.mem_union_right _ he) xe
  intro f hf xf
  exact uniq _ ((Finset.mem_union.mp hf).resolve_left (fun a' => n' (subset_verts a' xf))) xf

lemma oldMin (h : Minimum (insert {x,a,b} E) T) (cost : τ (insert {x,a,b} E) = τ E + 1)
    (f' : x ∉ verts E) (xt : x ∈ T) : Minimum E (T.erase x) := by
  refine ⟨?_,by have := h.2; have := Finset.card_erase_add_one xt; omega⟩
  intro e he
  obtain ⟨i,m'⟩ := h.1 _ (Finset.mem_insert_of_mem he)
  obtain ⟨ie,it⟩ := Finset.mem_inter.mp m'
  exact hit ie (Finset.mem_erase.mpr ⟨fun eq => f' (eq ▸ subset_verts he ie),it⟩)

variable [laws : Laws]
include laws

lemma crownTest (h : State E V s) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (nd : [x,y,z,b].Nodup) (leaf : deg E b = 1)
    (low : ∀ i ∈ ({x,y,z} : Pts), deg E i ≤ 1)
    (opp : ({x,y,z} : Pts) ∉ E)
    (xy : ¬ Compatible E x y) (xz : ¬ Compatible E x z) (yz : ¬ Compatible E y z) :
    3 ≤ s ∧ (s = 3 → V.card = E.card + 3 → ∃ t g, Whole E t g) := by
  simp [List.nodup_cons] at nd
  obtain ⟨l,k,j,i,p⟩ := crown hx hy hz (by grind) (by grind) (by grind)
  let J := pencil l k j i x y z ∪ E
  let W := ({l,k,j,i} : Pts) ∪ V
  have q : InQ J := pencilQ h.q p.nd (p.fresh.mono_right h.sub) opp
  have pr : τ E + 2 ≤ τ J := p.price q h.sub xy xz yz
  have vc : W.card = V.card + 4 := p.vc
  have mc : J.card = E.card + 4 := p.mc h.sub
  obtain ⟨r',s'⟩ := state q (show verts J ⊆ W from p.ground h.sub)
  have dj : deg J b = 1 := by
    apply leafUnion leaf
    rw [Attach.pencil_verts]
    have bn : b ∉ ({l,k,j,i} : Pts) := fun u' =>
      Finset.disjoint_left.mp p.fresh u' (h.sub (supp (by rw [leaf]; decide)))
    simp at bn ⊢
    grind
  have := s'.positive dj
  have := s'.eq
  have := h.eq
  refine ⟨by omega,?_⟩
  intro eq gap
  obtain rfl : r' = 1 := by omega
  obtain ⟨t,g,w'⟩ := s'.whole (by omega) dj
  have nd' := p.nd
  simp [List.nodup_cons] at nd'
  have f := pencil_frame (h := l) (k := k) (j := j) (i := i) (y := y) (z := z)
    (by simp [List.nodup_cons]; grind)
  have sub := (f.avoid x (by simp; grind) (by simp; grind) E (p.fresh.mono_right h.sub)
    low t g w'.inj w'.sub w'.eq).1
  exact ⟨t,g,w'.ofSub Finset.subset_union_right sub⟩

