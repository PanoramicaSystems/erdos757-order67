import SixPrice

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {i j k l m n : ℕ}
variable [laws : Laws]
include laws

lemma sixImpossible (h : State E V 3) (p : Pairs E V a b c d) (hu : u ∈ V) (hv : v ∈ V)
    (ne : u ≠ v) (bu : Inhibit E a b c d u) (bv : Inhibit E a b c d v) : False := by
  obtain ⟨i,j,k,l,m,n,r',nd,fr⟩ := fresh_seven V
  have fresh' : Disjoint ({i,j,k,l,m,n} : Pts) V := fr.mono_left (by simp [Finset.insert_subset_iff])
  have nd' : [i,j,k,l,m,n].Nodup := by simp [List.nodup_cons] at nd ⊢; grind
  simp [List.nodup_cons] at nd fr
  have fi : i ∉ V := fr.1
  have fj : j ∉ insert i V := by simp; grind
  have fk : k ∉ insert j (insert i V) := by simp; grind
  have fl : l ∉ insert k (insert j (insert i V)) := by simp; grind
  have fm : m ∉ insert l (insert k (insert j (insert i V))) := by simp; grind
  have fn : n ∉ insert m (insert l (insert k (insert j (insert i V)))) := by simp; grind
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
  have ij : Apart (insert {j,c,d} (insert {i,a,b} E)) i j := by
    intro e he ie je
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at ie; grind
    exact fj (s1.sub (subset_verts he je))
  obtain ⟨_,s3,_,v3,m3,_⟩ := s2.add (show i ∈ insert j (insert i V) by simp)
    (by simp) (by grind) ij fk
  have ku : Apart (insert {k,i,j} (insert {j,c,d} (insert {i,a,b} E))) k u := by
    intro e he ke ue
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at ue; grind
    exact fk (s2.sub (subset_verts he ke))
  obtain ⟨_,s4,_,v4,m4,_⟩ := s3.add (Finset.mem_insert_self ..)
    (by simp [hu]) (by grind) ku fl
  have kv : Apart (insert {l,k,u} (insert {k,i,j} (insert {j,c,d} (insert {i,a,b} E)))) k v := by
    intro e he ke ve
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at ve; grind
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at ve; grind
    exact fk (s2.sub (subset_verts he ke))
  obtain ⟨_,s5,_,v5,m5,_⟩ := s4.add (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    (by simp [hv]) (by grind) kv fm
  have lm : Apart (insert {m,k,v} (insert {l,k,u} (insert {k,i,j}
      (insert {j,c,d} (insert {i,a,b} E))))) l m := by
    intro e he le me
    rcases Finset.mem_insert.mp he with rfl|he
    · simp at le; grind
    exact fm (s4.sub (subset_verts he me))
  obtain ⟨_,s6,_,v6,m6,leaf⟩ := s5.add (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    (Finset.mem_insert_self ..) (by grind) lm fn
  have price := price6 p h.sub fresh' nd' hu hv bu bv s6.q
  unfold test6 at price
  have := s6.positive leaf
  have := s6.eq
  have := h.eq
  omega

