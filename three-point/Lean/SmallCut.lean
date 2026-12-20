import OneBad
import TwoBad

/-!
Two points of overlap already force strict slack. The small separator
argument is independent of the order bound in the three-point question.
-/
namespace Descent
open Liu757 OpenProblemsLab.HY
variable {A B : Family ℕ}

private theorem incompatible_at_shared (cost : τ (A ∪ B) = τ A + τ B)
    {x : ℕ} (a : Available A x) (b : Available B x) : False := by
  obtain ⟨T,ht,xt⟩ := a
  obtain ⟨U,hu,xu⟩ := b
  have h := tau_le (ht.1.union hu.1)
  have pop := Finset.card_pos.mpr (show (T ∩ U).Nonempty from
    ⟨x,Finset.mem_inter.mpr ⟨xt,xu⟩⟩)
  have eq := Finset.card_union_add_card_inter T U
  rw [ht.2,hu.2] at eq
  omega

variable (bound : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (prop4 : PropFour ℕ)
include bound prop4

private theorem cut_oriented (qa : InQ A) (qb : InQ B)
    (cost : τ (A ∪ B) = τ A + τ B)
    (budget : 3 * (verts A).card + A.card + (3 * (verts B).card + B.card) =
      9 * τ A + 9 * τ B + 3 * (verts A ∩ verts B).card)
    (small : (verts A ∩ verts B).card ≤ 2) {x : ℕ}
    (xa : x ∈ verts A) (xb : x ∈ verts B) (bad : ¬ Available A x) : False := by
  have sa := one_bad bound qa xa bad
  have sb := bound qb
  have eq : (verts A ∩ verts B).card = 2 := by omega
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ verts A ∩ verts B, x ≠ y := by
    by_contra! er
    have sub : verts A ∩ verts B ⊆ {x} :=
      fun y hy => Finset.mem_singleton.mpr (er y hy).symm
    have sz := Finset.card_le_card sub
    simp only [Finset.card_singleton] at sz
    omega
  obtain ⟨ya,yb⟩ := Finset.mem_inter.mp hy
  have badY : ¬ Available A y := by
    intro ay
    have sb' := one_bad bound qb yb (incompatible_at_shared cost ay)
    omega
  have sa' := two_bad bound prop4 qa xa ya ne bad badY
  obtain ⟨T,ht,ct,xt,yt⟩ := two_pay bound qa xa ya ne bad (by omega)
  obtain ⟨U,hu,xu,yu⟩ := tight_pair bound prop4 qb (by omega) x xb y yb
  have h := tau_le (ht.union hu.1)
  have sub : ({x,y} : Finset ℕ) ⊆ T ∩ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Finset.mem_inter.mpr ⟨xt,xu⟩
    · exact Finset.mem_inter.mpr ⟨yt,yu⟩
  have sz := Finset.card_le_card sub
  rw [Finset.card_pair ne] at sz
  have ce := Finset.card_union_add_card_inter T U
  rw [hu.2] at ce
  omega

theorem cut_strict (q : InQ (A ∪ B)) (d : Disjoint A B)
    (small : (verts A ∩ verts B).card ≤ 2)
    (pos : 0 < (verts A ∩ verts B).card) :
    9 * τ (A ∪ B) < 3 * (verts (A ∪ B)).card + (A ∪ B).card := by
  by_contra! le
  have qa : InQ A := q.mono Finset.subset_union_left
  have qb : InQ B := q.mono Finset.subset_union_right
  have sa := bound qa
  have sb := bound qb
  have sc := bound q
  have cap := tau_union_le qa.clean qb.clean
  have eq := Finset.card_union_add_card_inter (verts A) (verts B)
  rw [verts_union,Finset.card_union_of_disjoint d] at le sc
  have cost : τ (A ∪ B) = τ A + τ B := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨xa,xb⟩ := Finset.mem_inter.mp hx
  by_cases a : Available A x
  · have ab := incompatible_at_shared cost a
    rw [Finset.union_comm, Nat.add_comm] at cost
    rw [Finset.inter_comm] at small eq
    exact cut_oriented bound prop4 qb qa cost (by omega) small xb xa ab
  · exact cut_oriented bound prop4 qa qb cost (by omega) small xa xb a

end Descent
