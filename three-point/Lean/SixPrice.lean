import FourTest

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {i j k l m n : ℕ}

lemma triplePay (a' : x ∈ T) (b' : y ∈ T) (c' : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : 3 ≤ T.card := by
  have h : ({x,y,z} : Pts) ⊆ T := by simp [Finset.insert_subset_iff,a',b',c']
  have u := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp [xy,xz]), Finset.card_pair yz] at u
  exact u

/-- Finite payment argument. No bound on the size of the old family. -/
lemma localSix (nd : [i,j,k,l,m,n].Nodup) (abc : k ∈ T ∨ i ∈ T ∨ j ∈ T)
    (def' : n ∈ T ∨ l ∈ T ∨ m ∈ T) :
    2 ≤ T.card ∧ ((i ∈ T ∧ j ∈ T ∨
      (i ∈ T ∨ j ∈ T) ∧ (l ∈ T ∨ k ∈ T) ∧ (m ∈ T ∨ k ∈ T)) → 3 ≤ T.card) := by
  simp [List.nodup_cons] at nd
  obtain ⟨x,hx,x'⟩ : ∃ x ∈ T, x = i ∨ x = j ∨ x = k := by
    rcases abc with h|h|h <;> exact ⟨_,h,by simp⟩
  obtain ⟨y,hy,y'⟩ : ∃ y ∈ T, y = l ∨ y = m ∨ y = n := by
    rcases def' with h|h|h <;> exact ⟨_,h,by simp⟩
  refine ⟨pairPay hx hy (by grind),?_⟩
  rintro (⟨h1,h2⟩|⟨h,h1,h2⟩)
  · exact triplePay h1 h2 hy (by grind) (by grind) (by grind)
  obtain ⟨w,hw,u⟩ : ∃ w ∈ T, w = i ∨ w = j := by
    rcases h with h|h <;> exact ⟨_,h,by simp⟩
  by_cases hk : k ∈ T
  · exact triplePay hw hk hy (by grind) (by grind) (by grind)
  exact triplePay hw (h1.resolve_right hk) (h2.resolve_right hk) (by grind) (by grind) (by grind)

def test6 (E : Fam) (a b c d u v i j k l m n : ℕ) : Fam :=
  insert {n,l,m} (insert {m,k,v} (insert {l,k,u} (insert {k,i,j}
    (insert {j,c,d} (insert {i,a,b} E)))))

def Inhibit (E : Fam) (a b c d u : ℕ) : Prop :=
  ∀ T : Pts, Minimum E T → u ∈ T → a ∉ T ∧ b ∉ T ∧ c ∉ T ∧ d ∉ T

lemma price6 (p : Pairs E V a b c d) (sub : verts E ⊆ V)
    (fr : Disjoint ({i,j,k,l,m,n} : Pts) V) (nd : [i,j,k,l,m,n].Nodup)
    (hu : u ∈ V) (hv : v ∈ V) (bu : Inhibit E a b c d u) (bv : Inhibit E a b c d v)
    (q : InQ (test6 E a b c d u v i j k l m n)) :
    τ E + 3 ≤ τ (test6 E a b c d u v i j k l m n) := by
  obtain ⟨T,t,ct⟩ := q.clean.opt
  have sub' : E ⊆ test6 E a b c d u v i j k l m n := by
    intro e he
    simp [test6,he]
  have old := restrictCover (t.mono sub') sub
  have lo := tau_le old
  have sum := Finset.card_sdiff_add_card_inter T V
  have f : ∀ z ∈ ({i,j,k,l,m,n} : Pts), z ∈ T → z ∈ T \ V :=
    fun _ hz h => Finset.mem_sdiff.mpr ⟨h,Finset.disjoint_left.mp fr hz⟩
  have fi := f i (by simp)
  have fj := f j (by simp)
  have fk := f k (by simp)
  have fl := f l (by simp)
  have fm := f m (by simp)
  have fn := f n (by simp)
  have a1 := hit3 t (x := i) (y := a) (z := b) (by simp [test6])
  have a2 := hit3 t (x := j) (y := c) (z := d) (by simp [test6])
  have a3 := hit3 t (x := k) (y := i) (z := j) (by simp [test6])
  have a4 := hit3 t (x := l) (y := k) (z := u) (by simp [test6])
  have a5 := hit3 t (x := m) (y := k) (z := v) (by simp [test6])
  have a6 := hit3 t (x := n) (y := l) (z := m) (by simp [test6])
  obtain ⟨pos,pay⟩ := localSix nd (a3.imp fk (Or.imp fi fj)) (a6.imp fn (Or.imp fl fm))
  by_contra! bad
  have old' := opt old (by omega)
  have deny : (a ∈ T ∨ b ∈ T) → (c ∈ T ∨ d ∈ T) → False := by
    intro u' v'
    exact p.clash _ old' (u'.imp (fun h => Finset.mem_inter.mpr ⟨h,p.ha⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,p.hb⟩)) (v'.imp (fun h => Finset.mem_inter.mpr ⟨h,p.hc⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,p.hd⟩))
  have du : u ∈ T → a ∉ T ∧ b ∉ T ∧ c ∉ T ∧ d ∉ T := by
    intro h
    simpa [p.ha,p.hb,p.hc,p.hd] using bu _ old' (Finset.mem_inter.mpr ⟨h,hu⟩)
  have dv : v ∈ T → a ∉ T ∧ b ∉ T ∧ c ∉ T ∧ d ∉ T := by
    intro h
    simpa [p.ha,p.hb,p.hc,p.hd] using bv _ old' (Finset.mem_inter.mpr ⟨h,hv⟩)
  have more' : 3 ≤ (T \ V).card := by
    apply pay
    clear * - fi fj fk fl fm a1 a2 a4 a5 du dv deny
    grind
  omega

