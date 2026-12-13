module

public import Rank

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Counting occupied and unused anchor occurrences in a proposed deficient
family of a connected cubic deletion. Counting the unused pieces as well
as the unused incidences avoids an auxiliary subgraph rank argument.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W V : System α} {b : α → ℕ}
  {N : Finset (System α)} {e : Finset α}

/-- Total anchor multiplicity in a subfamily of pieces. -/
def occupancy (N : Finset (System α)) (b : α → ℕ) : ℕ :=
  ∑ C ∈ N, weight C b

theorem occupancy_ge_card (h : ∀ C ∈ N, 2 ≤ weight C b) :
    2 * N.card ≤ occupancy N b := by
  simpa [occupancy,Nat.mul_comm] using Finset.sum_le_sum (s := N)
    (f := fun _ => (2 : ℕ)) (g := fun C => weight C b) h

theorem PieceCaps.occupancy_upper (h : PieceCaps F b) (hs : N ⊆ comps F) :
    occupancy N b + 2 * ((comps F).card - N.card) ≤ weight F b := by
  have ht := occupancy_ge_card (N := comps F \ N) (b := b)
    (fun C hc => h.anchors C (Finset.mem_sdiff.mp hc).1)
  have hp := Finset.sum_sdiff (f := fun C => weight C b) hs
  unfold occupancy at *
  rw [sum_weight_comps h.inA] at hp
  rw [Finset.card_sdiff_of_subset hs] at ht
  omega

theorem PieceCaps.occupancy_capacity (h : PieceCaps F b) (hs : N ⊆ comps F) :
    (occupancy N b : ℤ) ≤ ((∑ C ∈ N, pieceCapacity C : ℕ) : ℤ) + Excess F b := by
  have h1 := Finset.sum_le_sum (s := N) (f := fun C => (weight C b : ℤ))
    (g := fun C => (pieceCapacity C : ℤ) + Excess C b)
    (fun _ hc => h.weight_le (hs hc))
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at h1
  exact h1.trans (add_le_add_right (h.excess_subset hs) _)

theorem UsesMarks.occupancy_residual (hm : UsesMarks F b V) (hw : W ⊆ V) :
    (∑ e ∈ W, e.card) + occupancy (W.biUnion (meetingPieces F)) (deg (V \ W)) ≤
      occupancy (W.biUnion (meetingPieces F)) b := by
  have h0 : UsesMarks F (deg W) W := ⟨(hm.mono hw).onVerts, fun _ _ => le_rfl⟩
  unfold occupancy
  apply le_trans (Nat.add_le_add_right h0.size_le _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C hc
  have hsub := (isClosedIn_of_mem_comps (meetingFamily_subset F W hc)).1
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [← deg_split hw]
  exact hm.count x (verts_mono hsub hx)

theorem weight_deg_pos (he : e ∈ V) (ht : (e ∩ verts C).Nonempty) :
    1 ≤ weight C (deg V) := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨hxe,hxC⟩ := Finset.mem_inter.mp hx
  exact (one_le_deg (mem_verts_of_mem he hxe)).trans
    (Finset.single_le_sum (f := deg V) (fun _ _ => Nat.zero_le _) hxC)

theorem pieceCapacity_sum_ge_card (N : Finset (System α)) :
    N.card ≤ ∑ C ∈ N, pieceCapacity C := by
  simpa using Finset.sum_le_sum (s := N) (f := fun _ => (1 : ℕ))
    (g := pieceCapacity) (fun C _ => pieceCapacity_pos C)

theorem canMeet_of_two_marks (ha : InA F) (hb : Sufficient F b)
    (hw : weight F b ≤ 2 * ncomp F) (hm : UsesMarks F b D)
    (hp : ∀ e ∈ D, 2 ≤ e.card)
    (hav : ∀ C ∈ comps F, ∀ x ∈ verts C, 0 < b x → Available C x) :
    CanMeet F D := by
  have htwo : ∀ C ∈ comps F, 2 ≤ weight C b := by
    intro C hc
    have h2 := (hb.component hc).two_le_weight
    rwa [ncomp_of_mem_comps hc,weight_restrictMarks,mul_one] at h2
  have hall : ∀ W ⊆ D, W.card ≤ (W.biUnion (meetingPieces F)).card := by
    intro W hwD
    have h1 := (hm.mono hwD).size_le
    have h2 := pair_size_lower (W := W) (fun e he => hp e (hwD he))
    have hsub := meetingFamily_subset F W
    have h3 := occupancy_ge_card (N := comps F \ W.biUnion (meetingPieces F)) (b := b)
      (fun C hc => htwo C (Finset.mem_sdiff.mp hc).1)
    have h4 := Finset.sum_sdiff (f := fun C => weight C b) hsub
    unfold occupancy at h3
    rw [Finset.card_sdiff_of_subset hsub] at h3
    rw [sum_weight_comps ha] at h4
    rw [ncomp_eq_card_comps] at hw
    omega
  obtain ⟨a, hcard, hopt, hit, -⟩ := hall_capacity (D := D) (meetingPieces F)
    (fun _ => 1) (by simpa using hall)
  apply canMeet_of_piece_meet ha a _ hit
  intro C hc
  rcases (a C).eq_empty_or_nonempty with he | he
  · obtain ⟨T,hT,-⟩ := exists_tauSet (ha.mono (isClosedIn_of_mem_comps hc).1).edges_nonempty
    exact ⟨T,hT,fun _ hg => by simp [he] at hg⟩
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (le_antisymm (hcard C) he.card_pos)
  obtain ⟨heD,hC⟩ := hopt C e (by rw [he]; simp)
  obtain ⟨x,hx⟩ := (mem_meetingPieces.mp hC).2
  obtain ⟨hxe,hxc⟩ := Finset.mem_inter.mp hx
  have hxd := mem_verts_of_mem heD hxe
  obtain ⟨T,hT,hxT⟩ := hav C hc x hxc ((one_le_deg hxd).trans (hm.count x (hm.onVerts hxd)))
  refine ⟨T,hT,fun g hg => ?_⟩
  rw [he, Finset.mem_singleton] at hg
  subst g
  exact ⟨x,Finset.mem_inter.mpr ⟨hxe,hxT⟩⟩

end PA757
