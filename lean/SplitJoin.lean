module

public import CutMarks

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Composing and combining splittings.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F G A B C : System α} {x p : α} {b : α → ℕ}

theorem Splits.self (ha : InA H) (hb : Sufficient H b)
    (hc : CutFree H ∨ H = ∅) : Splits H b H := by
  refine ⟨Finset.Subset.refl _,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro C hC
    rcases hc with hc|he
    · rw [comps_eq_singleton hc.connected ha, Finset.mem_singleton] at hC
      exact hC.symm ▸ hc
    · simp [he, comps, verts] at hC
  · simp
  · rw [remark_self hb]
    exact hb
  · rw [remark_self hb]
  · intro hn C hC
    simp [hc.resolve_left hn, comps, verts] at hC

theorem Splits.expand (hg : Splits F (remark H F b) G) (ha : InA H)
    (hf : F ⊆ H) (hv : verts F = verts H) (ht : tau F = tau H)
    (he : Excess F (remark H F b) ≤ Excess H b)
    (cross : ∀ e ∈ H \ F, ∀ C ⊆ F, Connected C → ¬ e ⊆ verts C)
    (sep : ∀ C ⊆ F, Connected C → ∃ x ∈ verts H, 0 < b x ∧ x ∉ verts C) :
    Splits H b G := by
  have hs := Finset.Subset.trans hg.sub hf
  refine ⟨hs, hg.verts_eq.trans hv, hg.tau_eq.trans ht, hg.free, ?_, ?_, ?_, ?_⟩
  · intro e he C hc
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    by_cases hF : e ∈ F
    · exact hg.crosses _ (Finset.mem_sdiff.mpr ⟨hF,hn⟩) _ hc
    exact cross _ (Finset.mem_sdiff.mpr ⟨he,hF⟩) _
      (Finset.Subset.trans (isClosedIn_of_mem_comps hc).1 hg.sub)
      (connected_component (ha.mono hs) hc)
  · rw [← remark_compose hg.sub hf b]
    exact hg.sufficient
  · rw [← remark_compose hg.sub hf b]
    exact hg.excess_le.trans he
  · intro _ C hc
    exact sep _ (Finset.Subset.trans (isClosedIn_of_mem_comps hc).1 hg.sub)
      (connected_component (ha.mono hs) hc)

theorem Splits.disjoint_union (hf : Splits A (restrictMarks A b) F)
    (hg : Splits B (restrictMarks B b) G)
    (ha : InA (A ∪ B)) (hb : Sufficient (A ∪ B) b) (hna : A.Nonempty) (hnb : B.Nonempty)
    (hd : Disjoint A B) (hv : Disjoint (verts A) (verts B)) :
    Splits (A ∪ B) b (F ∪ G) := by
  have hde := hd.mono hf.sub hg.sub
  have hdv := subset_disjoint_of_disjoint hf.sub hg.sub hv
  have hs : F ∪ G ⊆ A ∪ B := Finset.union_subset_union hf.sub hg.sub
  have hve : verts (F ∪ G) = verts (A ∪ B) := by
    rw [verts_union, verts_union, hf.verts_eq, hg.verts_eq]
  have haA := ha.mono Finset.subset_union_left
  have haB := ha.mono Finset.subset_union_right
  have ht : tau (F ∪ G) = tau (A ∪ B) := by
    rw [tau_union_of_disjoint (haA.mono hf.sub).edges_nonempty
      (haB.mono hg.sub).edges_nonempty hdv, hf.tau_eq, hg.tau_eq,
      tau_union_of_disjoint haA.edges_nonempty haB.edges_nonempty hv]
  refine ⟨hs, hve, ht, ?_, ?_, hb.remark hs, ?_, ?_⟩
  · intro C hc
    rcases comps_union_cases (ha.mono hs) hde hdv hc with h|h
    · exact hf.free C h
    · exact hg.free C h
  · intro e he C hc hes
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨x, hx⟩ := ha.edges_nonempty e he
    have hxc := hes hx
    rcases comps_union_cases (ha.mono hs) hde hdv hc with h|h
    · have hxA := verts_mono (Finset.Subset.trans (isClosedIn_of_mem_comps h).1 hf.sub) hxc
      have heA := (Finset.mem_union.mp he).resolve_right
        (fun heB => Finset.disjoint_left.mp hv hxA (mem_verts_of_mem heB hx))
      exact hf.crosses e (Finset.mem_sdiff.mpr ⟨heA,fun h => hn (Finset.mem_union_left _ h)⟩)
        C h hes
    · have hxB := verts_mono (Finset.Subset.trans (isClosedIn_of_mem_comps h).1 hg.sub) hxc
      have heB := (Finset.mem_union.mp he).resolve_left
        (fun heA => Finset.disjoint_left.mp hv (mem_verts_of_mem heA hx) hxB)
      exact hg.crosses e (Finset.mem_sdiff.mpr ⟨heB,fun h => hn (Finset.mem_union_right _ h)⟩)
        C h hes
  · have h1 := (excess_remark_le_iff haA hf.sub hf.verts_eq hf.tau_eq _).mp hf.excess_le
    have h2 := (excess_remark_le_iff haB hg.sub hg.verts_eq hg.tau_eq _).mp hg.excess_le
    rw [excess_remark_le_iff ha hs hve ht, ncomp_union_of_disjoint hdv,
      ncomp_union_of_disjoint hv, Finset.card_sdiff_of_subset hs, Finset.card_union_of_disjoint hd,
      Finset.card_union_of_disjoint hde]
    rw [Finset.card_sdiff_of_subset hf.sub] at h1
    rw [Finset.card_sdiff_of_subset hg.sub] at h2
    have h3 := Finset.card_le_card hf.sub
    have h4 := Finset.card_le_card hg.sub
    omega
  · intro _ C hc
    rcases comps_union_cases (ha.mono hs) hde hdv hc with h|h
    · have hb' : Sufficient (B ∪ A) b := by rw [Finset.union_comm]; exact hb
      obtain ⟨x, hx, hm, hn⟩ := hb'.away hnb (by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hv.symm, Finset.card_empty]; decide)
      exact ⟨x, verts_mono Finset.subset_union_right hx, hm,
        fun h' => hn (verts_mono (Finset.Subset.trans (isClosedIn_of_mem_comps h).1 hf.sub) h')⟩
    · obtain ⟨x, hx, hm, hn⟩ := hb.away hna (by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hv, Finset.card_empty]; decide)
      exact ⟨x, verts_mono Finset.subset_union_left hx, hm,
        fun h' => hn (verts_mono (Finset.Subset.trans (isClosedIn_of_mem_comps h).1 hg.sub) h')⟩

end PA757
