module

public import AtMostEnds

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 7. No degree-two point has more than two cubic neighbours.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K F : System α} {M : ℕ}
  {v a b d r s x y i : α} {e f g : Finset α}

namespace AtMost.Exit

variable (h : Exit K F v a b d r s f g M)

include h in
theorem protected_point (dx : deg K x ≤ 2) (dx' : 2 ≤ deg F x) : x ∉ verts (K \ F) := by
  rw [← deg_mem_iff]
  have := deg_split h.u.cut.sub.1 x
  omega

include h in
theorem either :
    (r ∉ f ∧ s ∉ f) ∨ (r ∉ g ∧ s ∉ g) := by
  have hr := mem_verts_of_mem h.edge (show r ∈ _ by simp)
  have hs := mem_verts_of_mem h.edge (show s ∈ _ by simp)
  have hf : f ∈ K \ F := by rw [h.u.cut.lost]; simp
  have hg : g ∈ K \ F := by rw [h.u.cut.lost]; simp
  have dr := one_le_deg hr
  have ds := one_le_deg hs
  have cond : 2 ≤ deg F r ∨ 2 ≤ deg F s := by
    by_contra! hn
    exact h.bad (pendant_available h.u.allowed.inA h.edge (by omega) (by omega))
  rcases cond with hr'|hs'
  · have nr := h.protected_point h.dr hr'
    by_cases hsf : s ∈ f
    · exact Or.inr ⟨fun hg' => nr (mem_verts_of_mem hg hg'),
        fun hsg => h.u.forbidden h.ds hsf hsg (h.outside hs)⟩
    exact Or.inl ⟨fun hf' => nr (mem_verts_of_mem hf hf'),hsf⟩
  have ns := h.protected_point h.ds hs'
  by_cases hrf : r ∈ f
  · exact Or.inr ⟨fun hrg => h.u.forbidden h.dr hrf hrg (h.outside hr),
      fun hg' => ns (mem_verts_of_mem hg hg')⟩
  exact Or.inl ⟨hrf,fun hf' => ns (mem_verts_of_mem hf hf')⟩

include h in
theorem impossible : False := by
  have hf : f ∈ K \ F := by rw [h.u.cut.lost]; simp
  have hg : g ∈ K \ F := by rw [h.u.cut.lost]; simp
  have left := h.bridge hf h.u.af (by simp) h.u.cut.distinct.1.symm
  have right := h.bridge hg h.u.bg (by simp) h.u.cut.distinct.2.1.symm
  have hb : ∃ x, Bridge F d r s x := by
    rcases h.either with ⟨hr,hs⟩|⟨hr,hs⟩
    · obtain ⟨x,_,hx⟩ := left hr hs
      exact ⟨x,hx⟩
    obtain ⟨y,_,hy⟩ := right hr hs
    exact ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hb
  have nr := h.protected_point h.dr (hz.contacts h.edge).1
  have ns := h.protected_point h.ds (hz.contacts h.edge).2
  obtain ⟨x,hxf,hx⟩ := left (fun hr => nr (mem_verts_of_mem hf hr))
    (fun hs => ns (mem_verts_of_mem hf hs))
  obtain ⟨y,hyg,hy⟩ := right (fun hr => nr (mem_verts_of_mem hg hr))
    (fun hs => ns (mem_verts_of_mem hg hs))
  have xy := hx.unique hy h.u.allowed.inA h.edge h.drF h.dsF
  have h2 := two_le_deg hf hg hxf (xy.symm ▸ hyg) h.u.cut.distinct.2.2
  have h2' := hx.degree
  have h3 := h.u.arms.allowed.subcubic x
  have h4 := deg_split h.u.cut.sub.1 x
  omega

end AtMost.Exit

theorem Minimum.atMostTwo [Infinite α] (h : Minimum H) (hcd : CubicDeletion H)
    (hl : Low α H.card (H.card + 1)) (hop : Opposite H) : AtMostTwo H := by
  intro v a b c d dv h1 h2 he da dc db
  have hh : AtMost.Frame H v a b c d := ⟨h,hcd,hl,hop,h1,h2,he,dv,da,db,dc⟩
  obtain ⟨F,f,g,r,s,hx⟩ := hh.exit
  exact hx.impossible

end PA757
