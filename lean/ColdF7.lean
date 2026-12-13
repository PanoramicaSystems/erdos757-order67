module

public import ColdCore

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Adding an independent triple of unavailable leaves keeps all four marks.
Its potential drop forces a copy of the excluded five-edge system.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A : System α} {x y z : α}
    {e : Finset α} {b : α → ℕ} {M L : ℕ}

/-- When all points of the added triple already have marks, no change to
the list of marks is needed. -/
theorem Sufficient.insert_marked (hs : Sufficient H b)
    (hsub : e ⊆ anchors H b) (hsize : 2 ≤ e.card) :
    Sufficient (insert e H) b := by
  refine ⟨fun x hx => hs.1 x (fun h => hx (verts_mono (Finset.subset_insert _ _) h)),?_⟩
  intro A ha hne
  by_cases hea : e ∈ A
  · apply hsize.trans
    apply Finset.card_le_card
    intro t ht
    exact Finset.mem_filter.mpr ⟨mem_verts_of_mem hea ht, Or.inl (mem_anchors.mp (hsub ht)).2⟩
  have hA : A ⊆ H := by
    intro f hf
    exact (Finset.mem_insert.mp (ha hf)).resolve_left (fun h => hea (h ▸ hf))
  apply (hs.2 A hA hne).trans
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht,hm⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨ht,hm.imp_right ?_⟩
  exact fun ht => verts_mono (Finset.sdiff_subset_sdiff
    (Finset.subset_insert e H) (Finset.Subset.refl A)) ht

theorem ColdCore.side_forced (h : ColdCore H b M L) (he : Earlier α M)
    (hLeaf : ∀ x ∈ anchors H b, deg H x = 1)
    (hApart : ∀ x ∈ anchors H b, ∀ y ∈ anchors H b, ¬ (adjGraph H).Adj x y)
    (hsub : e ⊆ anchors H b) (hsize : e.card = 3) : ¬ F7Free (insert e H) := by
  intro hfree
  have hlin : ∀ f ∈ H, (f ∩ e).card ≤ 1 := by
    intro f hf
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxf,hxe⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyf,hye⟩ := Finset.mem_inter.mp hy
    by_contra hne
    exact hApart x (hsub hxe) y (hsub hye) (adj_iff_incident.mpr ⟨hne,f,hf,hxf,hyf⟩)
  have hn : e ∉ H := by
    intro he'
    have hh := hlin _ he'
    rw [Finset.inter_self,hsize] at hh
    omega
  have hv : verts (insert e H) = verts H := by
    rw [verts_insert,Finset.union_eq_right.mpr (Finset.Subset.trans hsub anchors_vertices)]
  have hd : ∀ x ∈ e, deg (insert e H) x = 2 := by
    intro x hx
    rw [deg_insert_fresh hn,ite_eq_left hx,hLeaf x (hsub hx)]
  have ha : Allowed (insert e H) := by
    refine ⟨⟨IsL3_insert h.allowed.inA.1 hsize hlin,hfree⟩,?_,?_⟩
    · intro x
      by_cases hx : x ∈ e
      · rw [hd _ hx]; decide
      rw [deg_insert_fresh hn,ite_eq_right hx,Nat.add_zero]
      exact h.allowed.subcubic x
    · intro F hf hne
      by_cases hef : e ∈ F
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
        refine ⟨x,mem_verts_of_mem hef hx,?_⟩
        have := deg_mono hf x
        rw [hd _ hx] at this
        omega
      · apply h.allowed.noncubic F _ hne
        intro f hf'
        exact (Finset.mem_insert.mp (hf hf')).resolve_left (fun h' => hef (h' ▸ hf'))
  have hc : Connected (insert e H) := by
    apply Linked.grow h.conn hn
    rw [Finset.inter_eq_left.mpr (Finset.Subset.trans hsub anchors_vertices),hsize]
    decide
  have hb := h.enough.insert_marked hsub (by omega)
  have hm : (insert e H).card < M := by
    have := h.size
    rw [Finset.card_insert_of_notMem hn]
    omega
  have ht : tau H < tau (insert e H) := by
    by_contra! hu
    obtain ⟨T,hT,-⟩ := exists_tauSet ha.inA.edges_nonempty
    have ht : IsTransversal H T := fun f hf => hT.1 _ (Finset.mem_insert_of_mem hf)
    have ht' : IsTauSet H T := ⟨ht,le_antisymm (hT.2.le.trans hu) (tau_le_card ht)⟩
    obtain ⟨x,hx⟩ := hT.1 e (Finset.mem_insert_self _ _)
    obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
    exact h.bad x (hsub hxe) ⟨T,ht',hxt⟩
  have hle := he.excess_nonneg ha hb hm
  have hhi := h.excess
  unfold Excess U at hle hhi
  rw [hv,Finset.card_insert_of_notMem hn,hc.ncomp_eq_one ha.inA] at hle
  rw [h.conn.ncomp_eq_one h.allowed.inA] at hhi
  omega

/-- Three old leaves on an inserted edge cannot include the centre of a
new five-edge copy. The three spokes and the other side were all old. -/
theorem inserted_side (ha : Allowed H) (hd : ∀ x ∈ e, deg H x = 1)
    (hfree : ¬ F7Free (insert e H)) :
    ∃ w x p y q z r : α, Star3 H w x p y q z r ∧ e = {x,y,z} ∧ ({p,q,r} : Finset α) ∈ H := by
  obtain ⟨g,hg,hsub⟩ := exists_copy_of_not_F7Free hfree
  have hm : e ∈ f7edges g := by
    by_contra h
    apply not_subset_of_F7Free ha.inA.2 hg
    intro f hf
    exact (Finset.mem_insert.mp (hsub hf)).resolve_left (fun h' => h (h' ▸ hf))
  have h₁ : ({g 0,g 1,g 2} : Finset α) ∈ insert e H := hsub (by simp [f7edges])
  have h₂ : ({g 0,g 3,g 4} : Finset α) ∈ insert e H := hsub (by simp [f7edges])
  have h₃ : ({g 0,g 5,g 6} : Finset α) ∈ insert e H := hsub (by simp [f7edges])
  have n₁₂ : ({g 0,g 1,g 2} : Finset α) ≠ {g 0,g 3,g 4} :=
    ne_of_mem_not_mem (y := g 1) (by simp) (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hg.ne (by decide),hg.ne (by decide),hg.ne (by decide)⟩)
  have n₁₃ : ({g 0,g 1,g 2} : Finset α) ≠ {g 0,g 5,g 6} :=
    ne_of_mem_not_mem (y := g 1) (by simp) (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hg.ne (by decide),hg.ne (by decide),hg.ne (by decide)⟩)
  have n₂₃ : ({g 0,g 3,g 4} : Finset α) ≠ {g 0,g 5,g 6} :=
    ne_of_mem_not_mem (y := g 3) (by simp) (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hg.ne (by decide),hg.ne (by decide),hg.ne (by decide)⟩)
  have hn : g 0 ∉ e := by
    intro hx
    have ne : e ∉ H := by
      intro he
      rw [Finset.insert_eq_of_mem he] at hfree
      exact hfree ha.inA.2
    have hg₀ := three_le_deg (v := g 0) h₁ h₂ h₃ (by simp) (by simp) (by simp) n₁₂ n₁₃ n₂₃
    rw [deg_insert_fresh ne,hd _ hx,ite_eq_left hx] at hg₀
    omega
  have old : ∀ f ∈ insert e H, g 0 ∈ f → f ∈ H :=
    fun _ hf hx => (Finset.mem_insert.mp hf).resolve_left (fun h' => hn (h' ▸ hx))
  have m₁ := old _ h₁ (by simp)
  have m₂ := old _ h₂ (by simp)
  have m₃ := old _ h₃ (by simp)
  have d := Nat.le_antisymm (ha.subcubic (g 0))
    (three_le_deg (v := g 0) m₁ m₂ m₃ (by simp) (by simp) (by simp) n₁₂ n₁₃ n₂₃)
  have hs : ({g 1,g 3,g 5} : Finset α) ≠ {g 2,g 4,g 6} :=
    ne_of_mem_not_mem (y := g 1) (by simp) (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨hg.ne (by decide),hg.ne (by decide),hg.ne (by decide)⟩)
  simp only [f7edges,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h|h|h|h|h
  · exact (hn (by rw [h]; simp)).elim
  · exact (hn (by rw [h]; simp)).elim
  · exact (hn (by rw [h]; simp)).elim
  · refine ⟨g 0,g 1,g 2,g 3,g 4,g 5,g 6,star3_of_edges d m₁ m₂ m₃ n₁₂ n₁₃ n₂₃,h,?_⟩
    have hm' : ({g 2,g 4,g 6} : Finset α) ∈ insert e H := hsub (by simp [f7edges])
    exact (Finset.mem_insert.mp hm').resolve_left (by rw [h]; exact hs.symm)
  · rw [Finset.pair_comm (g 1) (g 2)] at m₁ n₁₂ n₁₃
    rw [Finset.pair_comm (g 3) (g 4)] at m₂ n₁₂ n₂₃
    rw [Finset.pair_comm (g 5) (g 6)] at m₃ n₁₃ n₂₃
    refine ⟨g 0,g 2,g 1,g 4,g 3,g 6,g 5,star3_of_edges d m₁ m₂ m₃ n₁₂ n₁₃ n₂₃,h,?_⟩
    have hm' : ({g 1,g 3,g 5} : Finset α) ∈ insert e H := hsub (by simp [f7edges])
    exact (Finset.mem_insert.mp hm').resolve_left (by rw [h]; exact hs)

end PA757
