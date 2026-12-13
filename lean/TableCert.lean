import TableCount
/- A complete list certificate with one exact witness for each augmentation.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def Shown (Gs : List Grid) (H : sys) := ∃ G ∈ Gs, Model G H

inductive Note where
  | few (w : Row)
  | f7 (w : Row)
  | double (i j : ℕ)
  | found (i : ℕ) (p : Row)

def verify (n m t : ℕ) (reps : List Grid) (G : Grid) : Note → Bool
  | .few w => smallCover G t w
  | .f7 w => bounded n G && fWitness n G w
  | .double i j => bounded n G && G.length == m && loose n G i j
  | .found i p =>
    match reps[i]? with
    | none => false
    | some L => decide (L.length ≤ m) && relabels G L p

def certify (n m t : ℕ) (reps : List Grid) : List Grid → List Note → Bool
  | [], [] => true
  | G :: more, w :: tail => verify n m t reps G w && certify n m t reps more tail
  | _, _ => false

structure Instance (H : sys) (n m t : ℕ) : Prop where
  a : InA H
  c : CutFree H
  nle : n ≤ (verts H).card
  eq : m = H.card
  cover : t ≤ tau H
  many : 1 < H.card

variable {gs reps : List Grid} {w : Note} {ws : List Note}

theorem verify.sound (s : Instance H n m t) (v : verify n m t reps G w) (h : Model G H) :
    Shown reps H := by
  obtain ⟨f,eq⟩ := h
  cases w with
  | few r => exact (smallCover.deny eq v s.cover).elim
  | f7 r =>
    obtain ⟨b,y⟩ := (Bool.and_eq_true ..).mp v
    exact (fWitness.deny y (chart eq b s.nle).inj (eq ▸ s.a.2)).elim
  | double i j =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at v
    exact (loose.deny (chart eq v.1.1 s.nle) (v.1.2.trans s.eq) s.a s.c s.many v.2).elim
  | found i p =>
    simp only [verify] at v
    split at v
    · contradiction
    next L he =>
      obtain ⟨q,h⟩ := (Bool.and_eq_true ..).mp v
      exact ⟨_,List.mem_of_getElem? he,relabels.sound eq h ((of_decide_eq_true q).trans_eq s.eq)⟩

theorem certify.sound (s : Instance H n m t) (v : certify n m t reps gs ws)
    (h : Shown gs H) : Shown reps H := by
  obtain ⟨G,hg,model⟩ := h
  induction gs generalizing ws with
  | nil => simp at hg
  | cons L tail ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨vw,vws⟩ := (Bool.and_eq_true ..).mp v
      rcases List.mem_cons.mp hg with rfl|h
      · exact verify.sound s vw model
      exact ih vws h

#print axioms certify.sound
end PA757.Review.Tables
