import AtomBound
/- Extra certificates for excess degree and violation of linearity.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

inductive Step where
  | ok (w : Note)
  | high (i : ℕ)
  | overlap (r s : Row) (i j : ℕ)

def conflict (n : ℕ) (G : Grid) (r s : Row) (i j : ℕ) :=
  bounded n G && bounded n [r,s] && hasRow G r && hasRow G s && mask r != mask s &&
  i != j && r.contains i && r.contains j && s.contains i && s.contains j

def trial (n m t : ℕ) (reps : List Grid) (G : Grid) : Step → Bool
  | .ok w => verify n m t reps G w
  | .high i => bounded n G && G.length == m && decide (i < n) && decide (3 < occ G i)
  | .overlap r s i j => conflict n G r s i j

def cubicTest (n m t : ℕ) (reps : List Grid) : List Grid → List Step → Bool
  | [], [] => true
  | G :: more, w :: tail => trial n m t reps G w && cubicTest n m t reps more tail
  | _, _ => false

variable {n m t k l : ℕ} {reps gs : List Grid} {r₁ r₂ : Row} {h : Step} {ws : List Step}

theorem conflict.deny (a : InA H) (c : Chart H G n f)
    (h : conflict n G r₁ r₂ k l) : False := by
  simp only [conflict,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,b⟩,er⟩,es⟩,ne⟩,kl⟩,kr⟩,lr⟩,ks⟩,ls⟩ := h
  have a1 : r₁ ∈ [r₁,r₂] := by simp
  have a2 : r₂ ∈ [r₁,r₂] := by simp
  have e1 : put f r₁ ∈ H := c.eq.symm ▸ hasRow.sound er
  have e2 : put f r₂ ∈ H := c.eq.symm ▸ hasRow.sound es
  have eq := eq_of_two_common a.1 e1 e2 (fun q => kl (c.same (within b a1 kr) (within b a1 lr) q))
    (put_mem.mpr ⟨k,kr,rfl⟩) (put_mem.mpr ⟨l,lr,rfl⟩)
    (put_mem.mpr ⟨k,ks,rfl⟩) (put_mem.mpr ⟨l,ls,rfl⟩)
  have sub : ∀ r s, r ∈ ([r₁,r₂] : Grid) → s ∈ ([r₁,r₂] : Grid) → put f r = put f s → ∀ i ∈ r, i ∈ s := by
    intro r s hr hs he i hi
    have hh : f i ∈ put f s := he ▸ put_mem.mpr ⟨i,hi,rfl⟩
    obtain ⟨j,hj,hq⟩ := put_mem.mp hh
    exact c.same (within b hs hj) (within b hr hi) hq ▸ hj
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (by rw [mask_bit,mask_bit];exact ⟨sub _ _ a1 a2 eq i,sub _ _ a2 a1 eq.symm i⟩)

theorem trial.sound (s : Instance H n m t) (d : Subcubic H)
    (v : trial n m t reps G h) (m0 : Model G H) : Shown reps H := by
  cases h with
  | ok r => exact verify.sound s v m0
  | high i =>
    simp only [trial,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
    obtain ⟨⟨⟨b,q⟩,hi⟩,high⟩ := v
    obtain ⟨f,c⟩ := m0.chart b s.nle
    have := d (f i)
    rw [c.degree (q.trans s.eq) hi] at this
    omega
  | overlap r t k l =>
    have b : bounded n G := by
      simp only [trial,conflict,Bool.and_eq_true] at v
      exact v.1.1.1.1.1.1.1.1.1
    obtain ⟨f,c⟩ := m0.chart b s.nle
    exact (conflict.deny s.a c v).elim

theorem cubicTest.sound (s : Instance H n m t) (d : Subcubic H)
    (v : cubicTest n m t reps gs ws) (h : Shown gs H) : Shown reps H := by
  obtain ⟨G,hg,model⟩ := h
  induction gs generalizing ws with
  | nil => simp at hg
  | cons L tail ih =>
    cases ws with
    | nil => simp [cubicTest] at v
    | cons w rest =>
      obtain ⟨ok,more⟩ := (Bool.and_eq_true ..).mp v
      rcases List.mem_cons.mp hg with rfl|inTail
      · exact trial.sound s d ok model
      exact ih more inTail

#print axioms cubicTest.sound
end PA757.Review.Tables
