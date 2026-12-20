import Frame
import Leaf

/-!
Counting consequences of the gap condition. These are independent of
the form of the attached frame.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

/-- A nonempty family of gap two uses all the supplied vertices. -/
theorem peel_support {G : Fam} {V : Pts} (hq : InQ G) (hv : verts G ⊆ V)
    (gap : V.card = G.card + 2) (big : 2 < V.card) : verts G = V := by
  have hne : G.Nonempty := Finset.card_pos.mp (by omega)
  have hg := hq.gap G (Finset.Subset.refl _) hne
  exact Finset.eq_of_subset_of_card_le hv (by omega)

/-- Deleting an edge with two distinct leaves would leave a nonempty
subfamily with gap at most one. -/
theorem leaves_separate {G : Fam} (hq : InQ G) (gap : (verts G).card = G.card + 2)
    (big : 3 < (verts G).card) {x y : ℕ} (hx : deg G x = 1) (hy : deg G y = 1)
    (ne : x ≠ y) : ∀ e ∈ G, x ∈ e → y ∉ e := by
  intro e he hxe hye
  have hsub := Finset.erase_subset e G
  have hm := Finset.card_erase_add_one he
  have hn : (G.erase e).Nonempty := Finset.card_pos.mp (by omega)
  have hg := hq.gap _ hsub hn
  have lost : ∀ z ∈ e, deg G z = 1 → z ∉ verts (G.erase e) := by
    intro z hze hz hmem
    obtain ⟨f,hf,hzf⟩ := mem_verts.mp hmem
    obtain ⟨hne,hf'⟩ := Finset.mem_erase.mp hf
    apply hne
    unfold deg at hz
    exact Finset.card_le_one_iff.mp hz.le (Finset.mem_filter.mpr ⟨hf',hzf⟩)
      (Finset.mem_filter.mpr ⟨he,hze⟩)
  have hu : insert x (insert y (verts (G.erase e))) ⊆ verts G :=
    Finset.insert_subset (subset_verts he hxe)
      (Finset.insert_subset (subset_verts he hye) (verts_mono hsub))
  have hnx : x ∉ insert y (verts (G.erase e)) := by
    simp [ne,lost x hxe hx]
  have hc := Finset.card_le_card hu
  rw [Finset.card_insert_of_notMem hnx,Finset.card_insert_of_notMem (lost y hye hy)] at hc
  omega

/-- The output of the compression uses the whole supplied ground,
is connected and tight, and has no leaves. -/
theorem finish_host
    (bound : ∀ {E : Fam}, InQ E → 9 * τ E ≤ 3 * (verts E).card + E.card)
    (prop4 : PropFour ℕ) {H : Fam} {V : Pts} (hq : InQ H) (hv : verts H ⊆ V)
    (gap : V.card = H.card + 2) (big : 14 < V.card) (hs : 3 * V.card + H.card ≤ 9 * τ H) :
    verts H = V ∧ Joined H ∧ 3 * (verts H).card + H.card = 9 * τ H ∧
      ∀ x, deg H x ≠ 1 := by
  have heq := peel_support hq hv gap (by omega)
  have ht : 3 * (verts H).card + H.card ≤ 9 * τ H := by rwa [heq]
  refine ⟨heq,?_,ht.antisymm (bound hq),tight_no_leaf bound prop4 hq ht⟩
  intro F hF hne hne' hd
  have ha := hq.gap _ hF hne
  have hb := hq.gap _ Finset.sdiff_subset hne'
  have hc := Finset.card_sdiff_add_card_eq_card hF
  have hd' := LeafProof.split_verts hF hd
  rw [heq] at hd'
  omega

end Descent
