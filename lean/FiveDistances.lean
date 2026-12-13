module

public import Solution

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
An exact four-point test for the finite witnesses.
-/

@[expose] public section

open Erdos757EightFifteenths
open scoped Pointwise

namespace PA757.FiniteCheck

variable {B : Set ℝ} {P : Finset ℝ} {a b c d x y z u v : ℝ}

theorem eleven_of_positive (hf : B.Finite) (hne : B.Nonempty)
    (hc : P.card = 5) (hp : ∀ x ∈ P, 0 < x)
    (hv : ∀ x ∈ P, x ∈ B - B) : 11 ≤ (B - B).ncard := by
  let N := P.image Neg.neg
  have hn : ∀ x ∈ N, x < 0 := by
    intro t ht
    obtain ⟨p, ha, rfl⟩ := Finset.mem_image.mp ht
    exact neg_neg_of_pos (hp p ha)
  have hn0 : 0 ∉ P ∪ N := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (lt_irrefl _) (hp _ h)
    exact (lt_irrefl _) (hn _ h)
  have hd : Disjoint P N := Finset.disjoint_left.mpr
    (fun t ht ht' => (hp t ht).not_ge (hn t ht').le)
  have hsub : (↑(insert 0 (P ∪ N)) : Set ℝ) ⊆ B - B := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · obtain ⟨r,hr⟩ := hne
      exact Set.mem_sub.mpr ⟨r,hr,r,hr,sub_self r⟩
    rcases Finset.mem_union.mp ht with ht|ht
    · exact hv _ ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨r,hr,s,hs,rfl⟩ := Set.mem_sub.mp (hv _ hp)
    exact Set.mem_sub.mpr ⟨s,hs,r,hr,by ring⟩
  have hh := Set.ncard_le_ncard hsub (hf.sub hf)
  have hn' : N.card = P.card := Finset.card_image_of_injective _ neg_injective
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hn0,
    Finset.card_union_of_disjoint hd, hn', hc] at hh
  exact hh

theorem five (hf : B.Finite) (hne : B.Nonempty)
    (hx : x ∈ B - B) (hy : y ∈ B - B) (hz : z ∈ B - B)
    (hu : u ∈ B - B) (hv : v ∈ B - B)
    (h : 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < u ∧ 0 < v)
    (hd : [x,y,z,u,v].Nodup) : 11 ≤ (B - B).ncard := by
  have hc := List.toFinset_card_of_nodup hd
  apply eleven_of_positive hf hne hc
  · simpa using h
  simp [hx,hy,hz,hu,hv]

theorem quad_real (hf : B.Finite) (ha : a ∈ B) (hb : b ∈ B)
    (hc : c ∈ B) (hd : d ∈ B) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hw : a+d ≠ b+c) (hl : a+c = b+b → a+d ≠ c+c)
    (hr : b+d = c+c → a+d ≠ b+b) : 11 ≤ (B - B).ncard := by
  have hX : b-a ∈ B - B := Set.mem_sub.mpr ⟨b,hb,a,ha,rfl⟩
  have hY : c-b ∈ B - B := Set.mem_sub.mpr ⟨c,hc,b,hb,rfl⟩
  have hZ : d-c ∈ B - B := Set.mem_sub.mpr ⟨d,hd,c,hc,rfl⟩
  have hR : c-a ∈ B - B := Set.mem_sub.mpr ⟨c,hc,a,ha,rfl⟩
  have hS : d-b ∈ B - B := Set.mem_sub.mpr ⟨d,hd,b,hb,rfl⟩
  have hT : d-a ∈ B - B := Set.mem_sub.mpr ⟨d,hd,a,ha,rfl⟩
  have hXZ : b-a ≠ d-c := by intro h; apply hw; linarith
  have hRS : c-a ≠ d-b := by intro h; apply hw; linarith
  by_cases h : c-a = d-c
  · have hXY : b-a ≠ c-b := by intro h'; exact hl (by linarith) (by linarith)
    apply five hf ⟨a,ha⟩ hX hY hZ hS hT
    · exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    simp [hXY,hXZ]
    repeat' constructor
    all_goals intro h; linarith
  by_cases h' : d-b = b-a
  · have hYZ : c-b ≠ d-c := by intro h''; exact hr (by linarith) (by linarith)
    apply five hf ⟨a,ha⟩ hX hY hZ hR hT
    · exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    simp [hYZ,hXZ]
    repeat' constructor
    all_goals intro h; linarith
  apply five hf ⟨a,ha⟩ hX hZ hR hS hT
  · exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  simp [hXZ,hRS,Ne.symm h,Ne.symm h']
  repeat' constructor
  all_goals intro h; linarith

end PA757.FiniteCheck
