module

public import FiveDistances

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Check every ordered four-point sublist by kernel evaluation on naturals.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.FiniteCheck

noncomputable def points (l : List ℕ) : Finset ℝ := (l.map (fun (n : ℕ) => (n : ℝ))).toFinset

def checkHeads (f : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: tail => f a tail && checkHeads f tail

def quadOK (a b c d : ℕ) : Bool :=
  decide (a < b ∧ b < c ∧ c < d ∧ a+d ≠ b+c ∧
    (a+c = b+b → a+d ≠ c+c) ∧ (b+d = c+c → a+d ≠ b+b))

def check4 (l : List ℕ) : Bool :=
  checkHeads (fun a => checkHeads (fun b => checkHeads (fun c =>
    checkHeads (fun d _ => quadOK a b c d)))) l

theorem heads {f : ℕ → List ℕ → Bool} {l l' : List ℕ} {a : ℕ}
    (hc : checkHeads f l = true) (hs : List.Sublist (a :: l') l) :
    ∃ tail, List.Sublist l' tail ∧ f a tail = true := by
  induction l with
  | nil => simp at hs
  | cons b l ih =>
    rw [checkHeads,Bool.and_eq_true] at hc
    rcases List.sublist_cons_iff.mp hs with h|⟨r,he,hr⟩
    · exact ih hc.2 h
    cases he
    exact ⟨l,hr,hc.1⟩

theorem quad_sublist {l : List ℕ} {a b c d : ℕ} (hc : check4 l = true)
    (hs : List.Sublist [a,b,c,d] l) : quadOK a b c d = true := by
  unfold check4 at hc
  obtain ⟨_,h1,h1'⟩ := heads hc hs
  obtain ⟨_,h2,h2'⟩ := heads h1' h1
  obtain ⟨_,h3,h3'⟩ := heads h2' h2
  obtain ⟨_,_,h4'⟩ := heads h3' h3
  exact h4'

theorem card_points {l : List ℕ} (hn : l.Nodup) : (points l).card = l.length := by
  rw [points,List.toFinset_card_of_nodup,List.length_map]
  exact hn.map (Nat.cast_injective (R := ℝ))

theorem mem_points {l : List ℕ} {x : ℝ} :
    x ∈ points l ↔ ∃ n ∈ l, (n : ℝ) = x := by
  simp only [points,List.mem_toFinset,List.mem_map]

noncomputable def chosen (B : Set ℝ) (l : List ℕ) : List ℕ :=
  open Classical in l.filter fun (n : ℕ) => decide ((n : ℝ) ∈ B)

theorem chosen_sublist (B : Set ℝ) (l : List ℕ) : List.Sublist (chosen B l) l :=
  List.filter_sublist

theorem chosen_eq {B : Set ℝ} {l : List ℕ} (hs : B ⊆ (points l : Set ℝ)) :
    (↑(points (chosen B l)) : Set ℝ) = B := by
  classical
  ext x
  rw [Finset.mem_coe,mem_points]
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hn).2
  intro hx
  obtain ⟨n,hn,rfl⟩ := mem_points.mp (hs hx)
  exact ⟨n,List.mem_filter.mpr ⟨hn,decide_eq_true hx⟩,rfl⟩

theorem length_four {l : List ℕ} (h : l.length = 4) : ∃ a b c d, l = [a,b,c,d] := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,t⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem points_is45 {l : List ℕ} (hn : l.Nodup) (hc : check4 l = true) :
    Is45 (points l : Set ℝ) := by
  intro B hsub hcard
  have hf := (Finset.finite_toSet (points l)).subset hsub
  have htail := chosen_sublist B l
  have he := chosen_eq hsub
  rw [← he,Set.ncard_coe_finset,card_points (hn.sublist htail)] at hcard
  obtain ⟨a,b,c,d,h⟩ := length_four hcard
  rw [h] at htail he
  have h0 := quad_sublist hc htail
  rw [quadOK,decide_eq_true_eq] at h0
  obtain ⟨hab,hbc,hcd,hw,hl,hr⟩ := h0
  apply quad_real (a := (a : ℝ)) (b := b) (c := c) (d := d) hf
  · rw [← he]; simp [points]
  · rw [← he]; simp [points]
  · rw [← he]; simp [points]
  · rw [← he]; simp [points]
  · exact_mod_cast hab
  · exact_mod_cast hbc
  · exact_mod_cast hcd
  · exact_mod_cast hw
  · exact_mod_cast hl
  exact_mod_cast hr

end PA757.FiniteCheck
