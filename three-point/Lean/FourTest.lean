import Rebuild

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {i j k l m n : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}

/-- The ground can contain isolates. -/
structure Pairs (E : Fam) (V : Pts) (a b c d : ℕ) : Prop where
  ha : a ∈ V
  hb : b ∈ V
  hc : c ∈ V
  hd : d ∈ V
  nd : [a,b,c,d].Nodup
  ab : Apart E a b
  cd : Apart E c d
  clash : ∀ T : Pts, Minimum E T → (a ∈ T ∨ b ∈ T) → (c ∈ T ∨ d ∈ T) → False

lemma restrictCover (h : IsTransversal E T) (s' : verts E ⊆ V) : IsTransversal E (T ∩ V) :=
  more h.inter_verts (Finset.inter_subset_inter (Finset.Subset.refl _) s')

lemma pairPay (x' : x ∈ T) (y' : y ∈ T) (xy : x ≠ y) : 2 ≤ T.card := by
  have h : ({x,y} : Pts) ⊆ T := by simp [Finset.insert_subset_iff,x',y']
  simpa [xy] using Finset.card_le_card h

def test4 (E : Fam) (a b c d i j k l : ℕ) : Fam :=
  insert {l,j,k} (insert {k,i,c} (insert {j,c,d} (insert {i,a,b} E)))

lemma price4 (p : Pairs E V a b c d) (sub : verts E ⊆ V)
    (fr : Disjoint ({i,j,k,l} : Pts) V) (nd : [i,j,k,l].Nodup)
    (q : InQ (test4 E a b c d i j k l)) : τ E + 2 ≤ τ (test4 E a b c d i j k l) := by
  obtain ⟨T,t,ct⟩ := q.clean.opt
  have sub' : E ⊆ test4 E a b c d i j k l :=
    (((Finset.subset_insert ..).trans (Finset.subset_insert ..)).trans
      (Finset.subset_insert ..)).trans (Finset.subset_insert ..)
  have old := restrictCover (t.mono sub') sub
  have lo := tau_le old
  have sum := Finset.card_sdiff_add_card_inter T V
  have f : ∀ z ∈ ({i,j,k,l} : Pts), z ∈ T → z ∈ T \ V :=
    fun _ hz h => Finset.mem_sdiff.mpr ⟨h,Finset.disjoint_left.mp fr hz⟩
  have za := hit3 t (x := i) (y := a) (z := b) (by simp [test4])
  have uc := hit3 t (x := j) (y := c) (z := d) (by simp [test4])
  have vi := hit3 t (x := k) (y := i) (z := c) (by simp [test4])
  have rim := hit3 t (x := l) (y := j) (z := k) (by simp [test4])
  have fi := f i (by simp)
  have fj := f j (by simp)
  have fk := f k (by simp)
  have fl := f l (by simp)
  have pos : 0 < (T \ V).card := Finset.card_pos.mpr (by
    rcases rim with h|h|h
    · exact ⟨_,fl h⟩
    · exact ⟨_,fj h⟩
    exact ⟨_,fk h⟩)
  by_contra! bad
  have m' := opt old (by omega)
  have deny : (a ∈ T ∨ b ∈ T) → (c ∈ T ∨ d ∈ T) → False := by
    intro u' v'
    exact p.clash _ m' (u'.imp (fun h => Finset.mem_inter.mpr ⟨h,p.ha⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,p.hb⟩)) (v'.imp (fun h => Finset.mem_inter.mpr ⟨h,p.hc⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,p.hd⟩))
  have uniq : ∀ u ∈ T \ V, ∀ v ∈ T \ V, u = v :=
    fun _ a' _ b' => Finset.card_le_one_iff.mp (show (T \ V).card ≤ 1 by omega) a' b'
  simp [List.nodup_cons] at nd
  grind

variable [laws : Laws]
include laws

lemma test4Build (h : State E V s) (p : Pairs E V a b c d) :
    ∃ (i j k l : ℕ) (r : ℕ), Disjoint ({i,j,k,l} : Pts) V ∧ [i,j,k,l].Nodup ∧
      State (test4 E a b c d i j k l) (insert l (insert k (insert j (insert i V)))) r ∧
      r + 2 ≤ s ∧ 0 < r ∧ deg (test4 E a b c d i j k l) l = 1 ∧
      (insert l (insert k (insert j (insert i V)))).card = V.card + 4 ∧
      (test4 E a b c d i j k l).card = E.card + 4 := by
  obtain ⟨i,fi⟩ := fresh V
  obtain ⟨j,fj⟩ := fresh (insert i V)
  obtain ⟨k,fk⟩ := fresh (insert j (insert i V))
  obtain ⟨l,fl⟩ := fresh (insert k (insert j (insert i V)))
  have nd : [i,j,k,l].Nodup := by
    simp [List.nodup_cons] at fj fk fl ⊢
    grind
  have fr : Disjoint ({i,j,k,l} : Pts) V := by simp at fj fk fl ⊢; grind
  have diff := p.nd
  have ha := p.ha
  have hb := p.hb
  have hc := p.hc
  have hd := p.hd
  simp [List.nodup_cons] at diff
  obtain ⟨_,s1,_,v1,m1,_⟩ := h.add ha hb (by grind) p.ab fi
  have cd : Apart (insert {i,a,b} E) c d := by
    intro e he ce
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at ce; grind
    exact p.cd e he ce
  obtain ⟨_,s2,_,v2,m2,_⟩ := s1.add (Finset.mem_insert_of_mem hc)
    (Finset.mem_insert_of_mem hd) (by grind) cd fj
  have ic : Apart (insert {j,c,d} (insert {i,a,b} E)) i c := by
    intro e he ie ce
    simp only [Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · simp at ie fj; grind
    · simp at ce; grind
    exact fi (h.sub (subset_verts he ie))
  obtain ⟨_,s3,_,v3,m3,_⟩ := s2.add (show i ∈ insert j (insert i V) by simp)
    (by simp [hc]) (by grind) ic fk
  have jk : Apart (insert {k,i,c} (insert {j,c,d} (insert {i,a,b} E))) j k := by
    intro e he je ke
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at je fj; grind
    exact fk (s2.sub (subset_verts he ke))
  obtain ⟨r,s4,_,v4,m4,leaf⟩ := s3.add (show j ∈ insert k (insert j (insert i V)) by simp)
    (by simp) (by simp at fk; grind) jk fl
  have pr := price4 p h.sub fr nd s4.q
  unfold test4 at pr
  have := h.eq
  have := s4.eq
  exact ⟨i,j,k,l,r,fr,nd,s4,by omega,s4.positive leaf,leaf,by omega,by unfold test4; omega⟩

