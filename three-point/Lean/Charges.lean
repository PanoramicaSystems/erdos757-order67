import Ledger
import ThreeBad
import SmallCut

namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}

lemma absent (q : InQ E) (h : Forced E x) (he : e ∈ E) (hx : x ∈ e) :
    τ (E.erase e) = τ E ∧ Forced (E.erase e) x := by
  have sub := Finset.erase_subset e E
  have eq : τ (E.erase e) = τ E := by
    refine (q.clean.tau_mono sub).antisymm ?_
    rw [← noSave q h]
    apply (q.clean.mono sub).tau_mono
    intro f hf
    obtain ⟨hf,hx'⟩ := memD.mp hf
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hf⟩
  refine ⟨eq,?_⟩
  rintro ⟨T,t,xt⟩
  have cov := addCover t.1 (hit hx xt)
  rw [Finset.insert_erase he] at cov
  exact h ⟨T,⟨cov,t.2.trans eq⟩,xt⟩

lemma zeroDeg (h : x ∉ verts E) : deg E x = 0 :=
  Nat.eq_zero_of_not_pos (fun p => h (supp p))

lemma State.removeIso (h : State E V s) (hx : x ∈ V) (i : x ∉ verts E) :
    verts E ⊆ V.erase x ∧ (V.erase x).card + 1 = V.card := by
  refine ⟨?_, Finset.card_erase_add_one hx⟩
  intro a ha
  exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,h.sub ha⟩

lemma uniso (h : verts E ⊆ V) (a : x ∈ V) (i : x ∉ verts E) :
    (verts E).card < V.card :=
  Finset.card_lt_card ⟨h,fun u => i (u a)⟩

variable [laws : Laws]
include laws

lemma State.two (h : State E V s) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (bx : Forced E x) (byy : Forced E y) : 6 ≤ s := by
  have iso : ∀ i j, i ∈ V → j ∈ V → i ≠ j → i ∉ verts E → Forced E j → 6 ≤ s := by
    intro i j hi hj n io bj
    obtain ⟨sub,ct⟩ := h.removeIso hi io
    obtain ⟨r,g⟩ := state h.q sub
    have := g.charge (Finset.mem_erase.mpr ⟨n.symm,hj⟩) bj
    have := g.eq
    have := h.eq
    omega
  by_cases ix : x ∈ verts E
  · by_cases iy : y ∈ verts E
    · have := two_bad Laws.bound Laws.four h.q ix iy ne bx byy
      have := Finset.card_le_card h.sub
      have := h.eq
      omega
    exact iso y x hy hx ne.symm iy bx
  exact iso x y hx hy ne ix byy

lemma State.three (h : State E V s) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (bx : Forced E x) (byy : Forced E y) (bz : Forced E z) : 7 ≤ s := by
  have iso : ∀ i j k, i ∈ V → j ∈ V → k ∈ V → i ≠ j → i ≠ k → j ≠ k →
      i ∉ verts E → Forced E j → Forced E k → 7 ≤ s := by
    intro i j k hi hj hk n m p io bj bk
    obtain ⟨sub,ct⟩ := h.removeIso hi io
    obtain ⟨r,g⟩ := state h.q sub
    have := g.two (Finset.mem_erase.mpr ⟨n.symm,hj⟩) (Finset.mem_erase.mpr ⟨m.symm,hk⟩) p bj bk
    have := g.eq
    have := h.eq
    omega
  by_cases ix : x ∈ verts E
  · by_cases iy : y ∈ verts E
    · by_cases iz : z ∈ verts E
      · have := three_bad Laws.bound Laws.four h.q ix iy iz
          (by simp [xy,xz,yz]) bx byy bz
        have := Finset.card_le_card h.sub
        have := h.eq
        omega
      exact iso z x y hz hx hy xz.symm yz.symm xy iz bx byy
    exact iso y x z hy hx hz xy.symm yz xz iy bx bz
  exact iso x y z hx hy hz xy xz yz ix byy bz

lemma State.apart (h : State E V 6) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (bx : Forced E x) (byy : Forced E y) : Apart E x y := by
  intro e he hxe hye
  obtain ⟨eq,b1⟩ := absent h.q bx he hxe
  have b2 := (absent h.q byy he hye).2
  have sub := Finset.erase_subset e E
  have g : State (E.erase e) V 5 := ⟨h.q.mono sub,(verts_mono sub).trans h.sub,by
    have := h.eq
    have := Finset.card_erase_add_one he
    omega⟩
  have := g.two hx hy ne b1 b2
  omega

lemma State.other (h : State E V 6) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y)
    (bx : Forced E x) (byy : Forced E y) (hz : z ∈ V) (xz : x ≠ z) (yz : y ≠ z) :
    Available E z := by
  by_contra bz
  have := h.three hx hy hz ne xz yz bx byy bz
  omega

lemma State.noCut (h : State H (verts H) 0) (j : Joined H)
    (sub : A ⊆ H) (n : A.Nonempty) (p : (H \ A).Nonempty)
    (small : (verts A ∩ verts (H \ A)).card ≤ 2) : False := by
  have pos : 0 < (verts A ∩ verts (H \ A)).card :=
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (j _ sub n p))
  have eq := Finset.union_sdiff_of_subset sub
  have q : InQ (A ∪ (H \ A)) := by rw [eq]; exact h.q
  have d : Disjoint A (H \ A) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp b).2 a
  have lt := cut_strict Laws.bound Laws.four q d small pos
  rw [eq] at lt
  have := h.eq
  omega

lemma State.noBridge (h : State H (verts H) 0) (j : Joined H)
    (sub : A ⊆ H) (n : A.Nonempty) (p : (H \ A).Nonempty)
    (small : ∀ u ∈ verts A, u ∈ verts (H \ A) → u = x ∨ u = y) : False := by
  apply h.noCut j sub n p
  have i : verts A ∩ verts (H \ A) ⊆ {x,y} := by
    intro u hu
    simpa using small u (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
  exact (Finset.card_le_card i).trans (by have := Finset.card_insert_le x {y}; simpa using this)

