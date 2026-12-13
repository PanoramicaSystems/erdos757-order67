module

public import Expensive
public import LowPred

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Deleting the corners of a leaf and accounting for its remaining contacts.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C : System α} {x y z w : α} {b : α → ℕ}
  {e f g : Finset α} {M L : ℕ}

def anchors (H : System α) (b : α → ℕ) := (verts H).filter fun x => 0 < b x

theorem mem_anchors : x ∈ anchors H b ↔ x ∈ verts H ∧ 0 < b x := Finset.mem_filter

theorem anchors_vertices : anchors H b ⊆ verts H := Finset.filter_subset _ _

theorem anchors_weight (H : System α) (b : α → ℕ) :
    ∑ x ∈ anchors H b, b x = weight H b := by
  rw [anchors,Finset.sum_filter,weight]
  apply Finset.sum_congr rfl
  intro x _
  split <;> omega

theorem anchors_card_le (H : System α) (b : α → ℕ) :
    (anchors H b).card ≤ weight H b := by
  rw [← anchors_weight, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun _ hx => (mem_anchors.mp hx).2)

/-- The putative remaining system after deletion of the two corners of a leaf. -/
structure ColdCore (H : System α) (b : α → ℕ) (M L : ℕ) : Prop where
  allowed : Allowed H
  conn : Connected H
  enough : Sufficient H b
  size : H.card + 3 ≤ M
  order : H.card + 3 ≤ L
  excess : Excess H b ≤ 23
  count : weight H b = 4
  many : 3 ≤ (anchors H b).card
  degs : ∀ x ∈ verts H, deg H x + b x ≤ 3
  bad : ∀ x ∈ anchors H b, ¬ Available H x

theorem ColdCore.upper (h : ColdCore H b M L) : U H ≤ 21 := by
  have hu := h.excess
  rw [Excess_eq,h.count,h.conn.ncomp_eq_one h.allowed.inA] at hu
  omega

theorem ColdCore.low (h : ColdCore H b M L) (hx : x ∈ anchors H b) : deg H x ≤ 2 := by
  obtain ⟨hx,bx⟩ := mem_anchors.mp hx
  have := h.degs x hx
  omega

theorem ColdCore.one (h : ColdCore H b M L) (hx : x ∈ anchors H b)
    (dx : deg H x = 2) : b x = 1 := by
  obtain ⟨hx,bx⟩ := mem_anchors.mp hx
  have := h.degs x hx
  omega

theorem component_two_anchors (hb : Sufficient H b) (hc : C ∈ comps H) :
    ∃ x ∈ anchors C b, ∃ y ∈ anchors C b, x ≠ y := by
  have h := (hb.component hc).two_le_marked (nonempty_of_mem_comps hc)
  apply Finset.one_lt_card.mp
  refine h.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hx,bx⟩ := Finset.mem_filter.mp hx
  rw [restrictMarks_apply hx] at bx
  exact mem_anchors.mpr ⟨hx,bx⟩

theorem Low.cost_all_bad [Infinite α] (hl : Low α M L)
    (he : Earlier α M) (ha : Allowed H) (hb : Sufficient H b)
    (hm : H.card + 3 ≤ M) (hn : H.card + 2 ≤ L)
    (hd : ∀ x ∈ verts H, deg H x + b x ≤ 3)
    (hu : ∀ x ∈ anchors H b, ¬ Available H x) :
    19 * (ncomp H : ℤ) ≤ Excess H b := by
  rw [← sum_Excess_comps ha.inA,ncomp_eq_card_comps]
  calc
    _ = ∑ _C ∈ comps H, (19 : ℤ) := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro C hc
      obtain ⟨x,hx,y,hy,hne⟩ := component_two_anchors hb hc
      obtain ⟨hx,bx⟩ := mem_anchors.mp hx
      obtain ⟨hy,by'⟩ := mem_anchors.mp hy
      have hcl := isClosedIn_of_mem_comps hc
      have hsize := Finset.card_le_card hcl.1
      have hxH := verts_mono hcl.1 hx
      have hyH := verts_mono hcl.1 hy
      have dx := hd x hxH
      have dy := hd y hyH
      rw [← excess_restrict C b]
      exact hl.expensive he (ha.component hc) (hb.component hc) (by omega) (by omega)
        hx hy hne (by rw [restrictMarks_apply hx]; exact bx)
        (by rw [restrictMarks_apply hy]; exact by')
        (by rw [component_deg hc hx]; omega) (by rw [component_deg hc hy]; omega)
        (fun hv => hu x (mem_anchors.mpr ⟨hxH,bx⟩) (closed_available_lift ha.inA hcl hv))
        (fun hv => hu y (mem_anchors.mpr ⟨hyH,by'⟩) (closed_available_lift ha.inA hcl hv))

theorem three_arm_contacts (ha : InA H) (he : e ∈ H) (hf : f ∈ H)
    (hg : g ∈ H) (hfe : f ≠ e) (hge : g ≠ e) (hfg : f ≠ g) :
    3 ≤ ((f ∪ g) \ e).card := by
  have hf3 := ha.1.card3 _ hf
  have hg3 := ha.1.card3 _ hg
  have h₁ := ha.1.linear _ hf _ he hfe
  have h₂ := ha.1.linear _ hg _ he hge
  have h₃ := ha.1.linear _ hf _ hg hfg
  have h₄ := Finset.card_union_add_card_inter f g
  have h₅ : ((f ∪ g) ∩ e).card ≤ (f ∩ e).card + (g ∩ e).card := by
    rw [Finset.union_inter_distrib_right]
    exact Finset.card_union_le _ _
  have h₆ := Finset.card_sdiff_add_card_inter (f ∪ g) e
  omega

theorem no_extend_one (ht : tau H = tau F + 2)
    (hlost : H \ F = {e,f,g}) (hze : z ∈ e) (hzg : z ∈ g) (hw : w ∈ f) :
    ¬Available F w := by
  rintro ⟨T,hT,hwT⟩
  have hc : IsTransversal H (insert z T) := by
    intro d hd
    by_cases h : d ∈ F
    · obtain ⟨v,hv⟩ := hT.1 d h
      exact ⟨v,Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.subset_insert _ _) hv⟩
    have hmem : d ∈ H \ F := Finset.mem_sdiff.mpr ⟨hd,h⟩
    rw [hlost] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨z,Finset.mem_inter.mpr ⟨hze,by simp⟩⟩
    · exact ⟨w,Finset.mem_inter.mpr ⟨hw,Finset.mem_insert_of_mem hwT⟩⟩
    · exact ⟨z,Finset.mem_inter.mpr ⟨hzg,by simp⟩⟩
  have h₁ := tau_le_card hc
  have h₂ := Finset.card_insert_le z T
  have h₃ := hT.2
  omega

end PA757
