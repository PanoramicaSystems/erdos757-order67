import Charts
/- Four triples on at most nine points that cannot be covered by two points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables

variable {K : sys} {a b c d : link} {p q r : ℝ}

structure FourLeft (K : sys) : Prop where
  lin : IsL3 K
  m : K.card = 4
  n : (verts K).card ≤ 9
  t : 3 ≤ tau K

def ThreeApart (K : sys) := ∃ a b c d : link, K = {a,b,c,d} ∧
  Disjoint a b ∧ Disjoint a c ∧ Disjoint b c
def ThreeTouch (K : sys) := ∃ a b c d : link, K = {a,b,c,d} ∧
  ¬Disjoint a b ∧ ¬Disjoint a c ∧ ¬Disjoint b c

namespace FourLeft
variable (h : FourLeft K)
include h

theorem no_two (eq : K = {a,b,c,d}) (pa : p ∈ a) (pb : p ∈ b)
    (qc : q ∈ c) (qd : q ∈ d) : False := by
  have cov : IsTransversal K {p,q} := by
    intro e he
    rw [eq] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ⟨p,Finset.mem_inter.mpr ⟨pa,by simp⟩⟩
    · exact ⟨p,Finset.mem_inter.mpr ⟨pb,by simp⟩⟩
    · exact ⟨q,Finset.mem_inter.mpr ⟨qc,by simp⟩⟩
    · exact ⟨q,Finset.mem_inter.mpr ⟨qd,by simp⟩⟩
  have := tau_le_card cov
  have := Finset.card_insert_le p ({q}:link)
  have := Finset.card_singleton q
  have := h.t
  omega

theorem apart (eq : K = {a,b,c,d}) : Disjoint a b ∨ Disjoint c d := by
  by_contra! no
  obtain ⟨p,pa,pb⟩ := Finset.not_disjoint_iff.mp no.1
  obtain ⟨q,qc,qd⟩ := Finset.not_disjoint_iff.mp no.2
  exact h.no_two eq pa pb qc qd

omit h in
theorem perm {a' b' c' d' : link} (e : K = {a',b',c',d'})
    (w : ∀ u : link, u = a' ∨ u = b' ∨ u = c' ∨ u = d' ↔ u = a ∨ u = b ∨ u = c ∨ u = d) :
    K = {a,b,c,d} := by
  ext u
  simp only [e,Finset.mem_insert,Finset.mem_singleton]
  exact w u

theorem shapes : ThreeApart K ∨ ThreeTouch K := by
  obtain ⟨a,b,c,d,_,_,_,_,_,_,eq⟩ := Finset.card_eq_four.mp h.m
  have e1 : K = {a,c,b,d} := perm eq (fun _ => by tauto)
  have e2 : K = {a,d,b,c} := perm eq (fun _ => by tauto)
  have e3 : K = {a,b,d,c} := perm eq (fun _ => by tauto)
  have e4 : K = {a,c,d,b} := perm eq (fun _ => by tauto)
  have e5 : K = {b,c,d,a} := perm eq (fun _ => by tauto)
  have z1 := h.apart eq
  have z2 := h.apart e1
  have z3 := h.apart e2
  suffices sol : ∀ i j k l : link, K = {i,j,k,l} →
      (Disjoint i j ∧ Disjoint i k ∧ Disjoint j k) ∨
      (¬Disjoint i j ∧ ¬Disjoint i k ∧ ¬Disjoint j k) → ThreeApart K ∨ ThreeTouch K by
    by_contra fail
    have a1 := mt (sol _ _ _ _ eq) fail
    have a2 := mt (sol _ _ _ _ e3) fail
    have a3 := mt (sol _ _ _ _ e4) fail
    have a4 := mt (sol _ _ _ _ e5) fail
    clear sol
    grind only
  intro i j k l eq alt
  exact alt.imp (fun g => ⟨_,_,_,_,eq,g⟩) (fun g => ⟨_,_,_,_,eq,g⟩)

theorem not_three (eq : K = {a,b,c,d}) (pa : p ∈ a) (pb : p ∈ b) (pc : p ∈ c) :
    False := by
  obtain ⟨q,hq⟩ := Finset.card_pos.mp
    (show 0 < d.card by rw [h.lin.card3 d (by rw [eq];simp)];decide)
  have cov : IsTransversal K {p,q} := by
    intro e he
    have h : e = a ∨ e = b ∨ e = c ∨ e = d := by simpa [eq] using he
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨p,Finset.mem_inter.mpr ⟨pa,by simp⟩⟩
    · exact ⟨p,Finset.mem_inter.mpr ⟨pb,by simp⟩⟩
    · exact ⟨p,Finset.mem_inter.mpr ⟨pc,by simp⟩⟩
    · exact ⟨q,Finset.mem_inter.mpr ⟨hq,by simp⟩⟩
  have := tau_le_card cov
  have := Finset.card_insert_le p ({q}:link)
  have := Finset.card_singleton q
  have := h.t
  omega

theorem different (eq : K = {a,b,c,d}) : a ≠ d := by
  intro e
  have four := h.m
  rw [eq,e,show ({d,b,c,d}:sys) = {b,c,d} by ext; simp] at four
  have := Finset.card_insert_le b ({c,d}:sys)
  have := Finset.card_insert_le c ({d}:sys)
  have := Finset.card_singleton d
  omega

end FourLeft
#print axioms FourLeft.shapes
end PA757.Review.Tables
