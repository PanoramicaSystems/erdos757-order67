module

public import FourPins

/-!
Pan Arabica Systems, private, 12 December 2026.
The bipartition classes recover a transversal at cost three.
If only two of their points can survive, small excess saves one unit.
-/
@[expose] public section
open E757
namespace PA757.Four

variable {α : Type*} [DecidableEq α] {H F : System α} {I T : Finset α}
    {a b c d e f : α} {M : ℕ}

private theorem restore (h : ∀ e ∈ H \ F, (e ∩ T).Nonempty)
    {P : Finset α} (hp : IsTransversal F P) :
    IsTransversal H (T ∪ P) := by
  intro e he
  by_cases heF : e ∈ F
  · exact isTransversal_mono Finset.subset_union_right hp e heF
  obtain ⟨x,hx⟩ := h e (Finset.mem_sdiff.mpr ⟨he,heF⟩)
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_union_left _ hxt⟩⟩

private theorem save (h : ∀ e ∈ H \ F, (e ∩ T).Nonempty) (hc : T.card = 3)
    (ha : a ∈ T) (av : Available F a) : tau H ≤ tau F + 2 := by
  obtain ⟨P,hp,haP⟩ := av
  have h₁ := tau_le_card (restore h hp.1)
  have h₂ := Finset.card_union_add_card_inter T P
  have h₃ := Finset.card_pos.mpr (show (T ∩ P).Nonempty from
    ⟨a,Finset.mem_inter.mpr ⟨ha,haP⟩⟩)
  have := hp.2
  omega

theorem Residue.exhaust (r : Residue H I M)
    (af : a ≠ f) (hc : T.card = 3) (ha : a ∈ T)
    (h : ∀ e ∈ H \ del H I, (e ∩ T).Nonempty)
    (hn : 8 ≤ (H \ del H I).card)
    (hl : 4 ≤ (isolates H I).card)
    (hm : ∀ e ∈ H \ del H I, ∀ x ∈ e, x ∈ verts (del H I) → x ∈ ({a,f} : Finset α)) :
    False := by
  let F := del H I
  have hs : F ⊆ H := del_subset H I
  have hd : Allowed F := r.allowed.mono hs
  have hw : Sufficient F (pins (verts F ∩ {a,f})) := by
    apply remark_pins (r.sufficient.remark hs)
    intro x hx hpx
    have hxi : x ∉ I := Finset.disjoint_left.mp (disjoint_verts_del H I) hx
    rw [remark_apply hx,pins_zero.mpr hxi,zero_add] at hpx
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (mem_verts_of_deg_pos hpx)
    exact hm e he x hxe hx
  have hsize : F.card < M := by have := Finset.card_le_card hs; have := r.size; omega
  have he := r.earlier.excess_nonneg hd hw hsize
  have hw' := hw.two_le_weight
  have hbound : weight F (pins (verts F ∩ {a,f})) = (verts F ∩ {a,f}).card := by
    rw [pins_card,← Finset.inter_assoc, Finset.inter_self]
  have hsub := Finset.inter_subset_right (s₁ := verts F) (s₂ := ({a,f} : Finset α))
  have hcount := Finset.card_le_card hsub
  have hpair := Finset.card_pair af
  have hu := U_del r.allowed.inA r.connected r.sub
  have hv := r.potential
  have hi := r.card
  obtain ⟨P,hp,-⟩ := exists_tauSet hd.inA.edges_nonempty
  have ht := tau_le_card (restore h hp.1)
  have ht' := hp.2
  have hsum := Finset.card_union_le T P
  let Q := pins (verts F ∩ {a,f})
  have hE : Excess F Q = U F + (weight F Q : ℤ) - 2 * (ncomp F : ℤ) := Excess_eq
  have hb : tau F + 3 ≤ tau H ∧ Excess F Q ≤ 3 ∧ 0 < (verts F ∩ {a,f}).card := by
    dsimp only [Q,F] at *
    omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hb.2.2
  have hk : 0 < ncomp F := by
    rw [ncomp_eq_card_comps]
    exact Finset.card_pos.mpr ⟨_, mem_comps.mpr ⟨x,(Finset.mem_inter.mp hx).1,rfl⟩⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hax : a ∈ verts F := (Finset.mem_inter.mp
    (show a ∈ verts F ∩ {a,f} by rw [heq]; simp)).1
  have hp' := r.earlier.available_global hd hw hsize (le_trans hb.2.1 (by decide)) hax
  have hs' := save h hc ha hp'
  have := hb.1
  dsimp only [F] at *
  omega

end PA757.Four
