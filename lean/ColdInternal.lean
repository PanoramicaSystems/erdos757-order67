module

public import ColdSides

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
An internal link forces a fork in one final piece.
-/

@[expose] public section

open E757
namespace PA757
namespace ColdSides

variable {α : Type*} [DecidableEq α] {H F A B G : System α} {b : α → ℕ}
  {x y z : α} {P Q : Finset α} {M L : ℕ}
  (s : ColdSides H F A B P Q b M L)
include s

theorem other_touches (hP : P ⊆ verts A) : ∃ x ∈ Q, x ∈ verts B := by
  obtain ⟨e,he,hB⟩ := Finset.mem_biUnion.mp (s.drop.meets_links s.right)
  obtain ⟨_,x,hx⟩ := mem_meetingPieces.mp hB
  obtain ⟨hx,hxB⟩ := Finset.mem_inter.mp hx
  rw [s.links] at he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact (Finset.disjoint_left.mp s.disjoint (hP hx) hxB).elim
  exact ⟨x,hx,hxB⟩

theorem missing_old (hB : anchors B b = ∅) :
    weight A b = 3 ∧ 2 ≤ (anchors A b).card := by
  have hw := s.old_total
  rw [← anchors_weight B b,hB,Finset.sum_empty,Nat.add_zero] at hw
  have hm := s.drop.many
  rw [s.old_split,hB,Finset.union_empty] at hm
  exact ⟨hw,hm⟩

theorem fork_home [Infinite α] (hP : P ⊆ verts A)
    (hz : z ∈ anchors A (remark H F b))
    (hi : ∀ x ∈ P, Incomp A z x) :
    ∃ G, AnchorHome A G (remark H F b) M L ∧
      4 ≤ U G ∧ z ∈ verts G ∧ P ⊆ verts G ∧ anchors A b ⊆ verts G := by
  obtain ⟨w,hw,hwB⟩ := s.other_touches hP
  obtain ⟨G,hg,hzG⟩ := s.home (anchors_vertices hz)
  have ht : ∀ x ∈ P, x ∈ verts G ∧ Incomp G z x :=
    fun x hx => hg.lift hzG hz (s.first_mark hx (hP hx)) (hi x hx)
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < P.card by rw [s.first_card]; decide)
  have hxG := (ht _ hx).1
  have hyG := (ht _ hy).1
  exact ⟨G,hg,hg.fork s.low hzG hxG hyG hz (s.first_mark hx (hP hx))
    (s.first_mark hy (hP hy)) hxy (s.nonadj hx hy) (ht _ hx).2 (ht _ hy).2,
    hzG,fun _ h => (ht _ h).1,s.lift_old hg hx hxG hw hwB⟩

theorem internal_old [Infinite α] (hP : P ⊆ verts A) (hz : z ∈ anchors A b) :
    4 + (weight A b : ℤ) ≤ Excess A (remark H F b) := by
  obtain ⟨w,hw,hwB⟩ := s.other_touches hP
  obtain ⟨G,hg,hu,-,hp,ho⟩ := s.fork_home hP (s.old_mark hz)
    (fun _ hx => s.old_conflict hz hx hw hwB)
  have hc := s.cost hg ho hp Finset.subset_union_left
  rw [s.first_card] at hc
  omega

theorem internal_cross [Infinite α] (hP : P ⊆ verts A) (hx : x ∈ Q)
    (hxA : x ∈ verts A) (hz : z ∈ anchors B b) :
    5 + (weight A b : ℤ) ≤ Excess A (remark H F b) := by
  obtain ⟨G,hg,hu,hxG,hp,ho⟩ := s.fork_home hP (s.switch.first_mark hx hxA)
    (fun _ h => (s.pair_conflict h hx hz).symm)
  have hr := Finset.insert_subset_iff.mpr ⟨hxG,hp⟩
  have hc := s.cost hg ho hr (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ hx, Finset.subset_union_left⟩)
  rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp s.disj hx),s.first_card] at hc
  omega

theorem no_internal [Infinite α] (hP : P ⊆ verts A) : False := by
  obtain ⟨p,hp⟩ := s.first_ne
  obtain ⟨q,hq,hqB⟩ := s.other_touches hP
  have ht := s.total
  have hsum := s.old_total
  have hA := s.one_link hp (hP hp) hq hqB
  have hB := s.reverse.switch.one_link hq hqB hp (hP hp)
  rcases (anchors B b).eq_empty_or_nonempty with hn|⟨z,hz⟩
  · obtain ⟨hw,hm⟩ := s.missing_old hn
    obtain ⟨w,hw',-⟩ := Finset.one_lt_card.mp hm
    have := s.internal_old hP hw'
    omega
  by_cases hQ : Q ⊆ verts B
  · have hB' := s.reverse.switch.internal_old hQ hz
    rcases (anchors A b).eq_empty_or_nonempty with ha|⟨w,hw⟩
    · have := (s.reverse.missing_old ha).1
      omega
    have := s.internal_old hP hw
    omega
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr hQ
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  have hc := s.internal_cross hP hx ((s.switch.first_side hx).resolve_right hn) hz
  omega

end ColdSides
end PA757
