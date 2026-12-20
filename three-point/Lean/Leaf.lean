import OPL.Liu757.Prescription

/-!
The structural consequences of the transversal bound and Proposition Four
used in the descent. Both results are explicit arguments throughout.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

variable {E F B : Family ℕ} {I V : Finset ℕ} {t : Fin 3} {g : Fin 9 → ℕ}

namespace LeafProof

set_option maxRecDepth 3000
set_option maxHeartbeats 2500000

/-- Each port occurs in the block and is outside the interior. -/
private lemma ports :
    ∀ t : Fin 3, (1 : Fin 9) ∈ verts (Block.base t) ∧ 2 ∈ verts (Block.base t) ∧
      (1 : Fin 9) ∉ Block.interior ∧ (2 : Fin 9) ∉ Block.interior := by
  decide +kernel

/-- On paying for both ports, each block needs only two more vertices. -/
private lemma both :
    ∀ t : Fin 3, ∃ i j : Fin 9, ∀ e ∈ Block.base t,
      (1 : Fin 9) ∈ e ∨ 2 ∈ e ∨ i ∈ e ∨ j ∈ e := by
  decide +kernel

/-- A leaf of the full system cannot be internal to a block. -/
private lemma double :
    ∀ t : Fin 3, ∀ i ∈ Block.interior, ∃ e ∈ Block.base t, ∃ f ∈ Block.base t,
      i ∈ e ∧ i ∈ f ∧ e ≠ f := by
  decide +kernel

lemma outside (hg : Function.Injective g) (hb : Block.edges g t ⊆ E)
    {x : ℕ} (hx : deg E x = 1) : x ∉ Block.inside g := by
  intro hxI
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hxI
  obtain ⟨e,he,f,hf,hie,hif,hne⟩ := double t i hi
  apply hne
  apply Finset.image_injective hg
  unfold deg at hx
  exact Finset.card_le_one_iff.mp hx.le
    (Finset.mem_filter.mpr ⟨hb (Finset.mem_image_of_mem _ he),Finset.mem_image_of_mem g hie⟩)
    (Finset.mem_filter.mpr ⟨hb (Finset.mem_image_of_mem _ hf),Finset.mem_image_of_mem g hif⟩)

/-- The prescribable three-point transversal also hits the possible extra edge. -/
lemma drop_three (hc : Clean E) (hr : Removable E B I) (h7 : (Inc E I).card ≤ 7) :
    τ E ≤ τ (del E I) + 3 := by
  have hi := hr.seven
  have hb := hr.six
  have ⟨x,hx,hex⟩ : ∃ x ∈ I, ∀ f ∈ Inc E I \ B, x ∈ f := by
    rcases (Inc E I \ B).eq_empty_or_nonempty with ho|⟨e,he⟩
    · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
      exact ⟨x,hx,by simp [ho]⟩
    · have hun : (Inc E I \ B).card ≤ 1 := by
        have := Finset.card_sdiff_add_card_eq_card hr.contact
        omega
      obtain ⟨x,hxe,hx⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (Finset.mem_sdiff.mp he).1).2
      exact ⟨x,hx,fun f hf => (Finset.card_le_one_iff.mp hun he hf) ▸ hxe⟩
  obtain ⟨T,hxt,ht,hbT⟩ := hr.prescribe x hx
  have hstrip : Strip E I T := by
    intro e he hd
    by_cases heb : e ∈ B
    · exact hbT e heb
    · exact ⟨x, Finset.mem_inter.mpr
        ⟨hex e (Finset.mem_sdiff.mpr ⟨mem_inc.mpr ⟨he,hd⟩,heb⟩),hxt⟩⟩
  exact (hstrip.tau hc).trans (Nat.add_le_add_left ht _)

lemma ground_del (hv : verts E ⊆ V) (I : Finset ℕ) : verts (del E I) ⊆ V \ I := by
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨hv (verts_mono (del_subset E I) hx),
    Finset.disjoint_left.mp (verts_del_disjoint E I) hx⟩

/-- An intact block deleted without creating isolates gains at most two in
the cover number when the residual family is pair-compatible. -/
lemma drop_two (hg : Function.Injective g) (hb : Block.edges g t ⊆ E)
    (hi : Inc E (Block.inside g) = Block.edges g t)
    (hv : verts (del E (Block.inside g)) = verts E \ Block.inside g)
    (hp : PairCompatible (del E (Block.inside g))) :
    τ E ≤ τ (del E (Block.inside g)) + 2 := by
  have port : ∀ i ∈ verts (Block.base t), i ∉ Block.interior →
      g i ∈ verts (del E (Block.inside g)) := by
    intro i hi hni
    obtain ⟨e,he,hie⟩ := mem_verts.mp hi
    rw [hv]
    refine Finset.mem_sdiff.mpr ⟨mem_verts.mpr ⟨_,hb (Finset.mem_image_of_mem _ he),
      Finset.mem_image_of_mem g hie⟩,?_⟩
    intro hh
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hh
    exact hni (hg heq ▸ hj)
  obtain ⟨ha,hb',hna,hnb⟩ := ports t
  obtain ⟨T,hT,h1,h2⟩ := hp _ (port 1 ha hna) _ (port 2 hb' hnb)
  obtain ⟨i,j,hcover⟩ := both t
  have hh : IsTransversal E (insert (g i) (insert (g j) T)) := by
    intro e he
    by_cases hd : Disjoint e (Block.inside g)
    · obtain ⟨x,hx⟩ := hT.1 e (mem_del.mpr ⟨he,hd⟩)
      obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem hxt)⟩⟩
    · have hm : e ∈ Inc E (Block.inside g) := mem_inc.mpr ⟨he,hd⟩
      rw [hi] at hm
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
      rcases hcover f hf with h|h|h|h
      · exact ⟨g 1,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)⟩⟩
      · exact ⟨g 2,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2)⟩⟩
      · exact ⟨g i,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h,Finset.mem_insert_self ..⟩⟩
      · exact ⟨g j,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h,
          Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩⟩
  have ht := hT.2
  have ha' := Finset.card_insert_le (g i) (insert (g j) T)
  have hb'' := Finset.card_insert_le (g j) T
  exact (tau_le hh).trans (by omega)

/-- Cope with either requested point lying outside this component. -/
private lemma pair_opt (hc : Clean E) (hp : PairCompatible E) (x y : ℕ) :
    ∃ T, Minimum E T ∧ (x ∈ verts E → x ∈ T) ∧ (y ∈ verts E → y ∈ T) := by
  by_cases hx : x ∈ verts E
  · by_cases hy : y ∈ verts E
    · obtain ⟨T,ht,hx',hy'⟩ := hp x hx y hy
      exact ⟨T,ht,fun _ => hx',fun _ => hy'⟩
    · obtain ⟨T,ht,hx',_⟩ := hp x hx x hx
      exact ⟨T,ht,fun _ => hx',fun hy' => False.elim (hy hy')⟩
  · by_cases hy : y ∈ verts E
    · obtain ⟨T,ht,hy',_⟩ := hp y hy y hy
      exact ⟨T,ht,fun hx' => False.elim (hx hx'),fun _ => hy'⟩
    · obtain ⟨T,ht⟩ := hc.opt
      exact ⟨T,ht,fun hx' => False.elim (hx hx'),fun hy' => False.elim (hy hy')⟩

lemma pair_union (hc : Clean E) (hf : Clean F) (hd : Disjoint (verts E) (verts F))
    (hp : PairCompatible E) (hq : PairCompatible F) : PairCompatible (E ∪ F) := by
  intro x hx y hy
  obtain ⟨T,ht,hxt,hyt⟩ := pair_opt hc hp x y
  obtain ⟨U,hu,hxu,hyu⟩ := pair_opt hf hq x y
  have hd' := hd.mono ht.sub hu.sub
  rw [verts_union] at hx hy
  refine ⟨T ∪ U,⟨ht.1.union hu.1,?_⟩,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd',ht.2,hu.2,tau_add hc hf hd]
  · exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp hxt hxu)
  · exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp hyt hyu)

lemma unique_edge {x : ℕ} (hx : deg E x = 1) :
    ∃ e ∈ E, x ∈ e ∧ ∀ f ∈ E, x ∈ f → f = e := by
  unfold deg at hx
  obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans_eq hx.symm)
  obtain ⟨he',hxe⟩ := Finset.mem_filter.mp he
  exact ⟨e,he',hxe,fun _ hf hxf => Finset.card_le_one_iff.mp hx.le
    (Finset.mem_filter.mpr ⟨hf,hxf⟩) he⟩

lemma pair_no_leaf (hq : InQ E) (hp : PairCompatible E) : ∀ x, deg E x ≠ 1 := by
  intro x hx
  obtain ⟨e,he,hxe,hu⟩ := unique_edge hx
  have hc := hq.l3.card3 e he
  have he' := Finset.card_erase_add_one hxe
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e.erase x).card by omega)
  obtain ⟨hyx,hye⟩ := Finset.mem_erase.mp hy
  obtain ⟨T,ht,hxt,hyt⟩ := hp x (subset_verts he hxe) y (subset_verts he hye)
  have hh : IsTransversal E (T.erase x) := by
    intro f hf
    by_cases hxf : x ∈ f
    · rw [hu f hf hxf]
      exact ⟨y,Finset.mem_inter.mpr ⟨hye,Finset.mem_erase.mpr ⟨hyx,hyt⟩⟩⟩
    · obtain ⟨z,hz⟩ := ht.1 f hf
      obtain ⟨hzf,hzt⟩ := Finset.mem_inter.mp hz
      have hzx : z ≠ x := fun h => hxf (h ▸ hzf)
      exact ⟨z,Finset.mem_inter.mpr ⟨hzf,Finset.mem_erase.mpr ⟨hzx,hzt⟩⟩⟩
  exact (Finset.card_erase_lt_of_mem hxt).not_ge ((tau_le hh).trans' ht.2.le)

variable (bound : ∀ {E : Family ℕ}, InQ E → 9 * τ E ≤ 3 * (verts E).card + E.card)

include bound in
lemma bare_step (hq : InQ E) (ht : 3 * (verts E).card + E.card ≤ 9 * τ E)
    (ih : ∀ F : Family ℕ, F.card < E.card → InQ F →
      3 * (verts F).card + F.card ≤ 9 * τ F → PairCompatible F) : Bare E := by
  intro t g hg hb
  by_contra hsmall
  have hr := Block.removable hg hb
  have hdrop := drop_three hq.clean hr (by omega)
  have hq' := hq.mono (del_subset E (Block.inside g))
  have hcost := bound hq'
  have hv := verts_del_card hr.used
  have hm := inc_card_add_del E (Block.inside g)
  have hl := Finset.card_le_card hr.contact
  have h7 := hr.seven
  have h6 := hr.six
  have hi : Inc E (Block.inside g) = Block.edges g t :=
    (Finset.eq_of_subset_of_card_le hr.contact (by omega)).symm
  have hv' : verts (del E (Block.inside g)) = verts E \ Block.inside g := by
    have := Finset.card_sdiff_add_card_eq_card hr.used
    exact Finset.eq_of_subset_of_card_le (ground_del (Finset.Subset.refl _) _) (by omega)
  have hp := ih _ (by omega) hq' (by omega)
  have := drop_two hg hb hi hv' hp
  omega

include bound in
lemma critical (hq : InQ E) (ht : 3 * (verts E).card + E.card ≤ 9 * τ E) :
    Critical E := by
  intro e he
  have hsub := Finset.erase_subset e E
  have hh := bound (hq.mono hsub)
  have hv := Finset.card_le_card (verts_mono hsub)
  have hm := Finset.card_erase_add_one he
  omega

lemma split_verts (hF : F ⊆ E) (hd : Disjoint (verts F) (verts (E \ F))) :
    (verts E).card = (verts F).card + (verts (E \ F)).card := by
  have h := verts_union F (E \ F)
  rw [Finset.union_sdiff_of_subset hF] at h
  rw [h,Finset.card_union_of_disjoint hd]

end LeafProof

open LeafProof

variable (bound : ∀ {E : Family ℕ}, InQ E → 9 * τ E ≤ 3 * (verts E).card + E.card)
  (prop4 : PropFour ℕ)

include bound prop4

/-- Equality forces pair compatibility, including for disconnected systems.
In a connected piece, the tight smaller systems exclude scored blocks,
so the first branch of Proposition Four cannot apply. -/
theorem tight_pair (hq : InQ E) (ht : 3 * (verts E).card + E.card ≤ 9 * τ E) :
    PairCompatible E := by
  induction hm : E.card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    have ih' : ∀ F : Family ℕ, F.card < E.card → InQ F →
        3 * (verts F).card + F.card ≤ 9 * τ F → PairCompatible F := by
      intro F hlt hqF htF
      exact ih F.card (hm ▸ hlt) hqF htF rfl
    rcases E.eq_empty_or_nonempty with he|hne
    · subst E
      intro x hx
      simp [verts] at hx
    by_cases hj : Joined E
    · have hp : Piece E := ⟨hne,hq.clean,critical bound hq ht,hj⟩
      have hb := bare_step bound hq ht ih'
      have hg := hq.gap E (Finset.Subset.refl _) hne
      rcases (prop4 E E hq.admiss hp).bound with h|h
      · unfold excess pot potOn at h
        rw [hb.zero,hq.bill] at h
        omega
      · exact h.2.2
    · unfold Joined at hj
      push Not at hj
      obtain ⟨F,hF,hfn,hgn,hd⟩ := hj
      have hG : E \ F ⊆ E := Finset.sdiff_subset
      have hqf := hq.mono hF
      have hqg := hq.mono hG
      have hbf := bound hqf
      have hbg := bound hqg
      have he := Finset.union_sdiff_of_subset hF
      have hv := split_verts hF hd
      have hu := tau_add hqf.clean hqg.clean hd
      rw [he] at hu
      have hc := Finset.card_sdiff_add_card_eq_card hF
      have hfc := Finset.card_pos.mpr hfn
      have hgc := Finset.card_pos.mpr hgn
      have hpf := ih' F (by omega) hqf (by omega)
      have hpg := ih' (E \ F) (by omega) hqg (by omega)
      have hp := pair_union hqf.clean hqg.clean hd hpf hpg
      rwa [he] at hp

/-- Every embedding in a tight family has at least eight incident edges. -/
theorem tight_bare (hq : InQ E) (ht : 3 * (verts E).card + E.card ≤ 9 * τ E) :
    Bare E :=
  bare_step bound hq ht (fun _ _ => tight_pair bound prop4)

/-- Tight families have no degree-one vertices. -/
theorem tight_no_leaf (hq : InQ E) (ht : 3 * (verts E).card + E.card ≤ 9 * τ E) :
    ∀ x, deg E x ≠ 1 :=
  pair_no_leaf hq (tight_pair bound prop4 hq ht)

/-- Even if subfamily deletion strands the original leaf as an isolated
vertex, retaining it on the ground rules out equality. -/
private lemma no_tight_subleaf {x : ℕ} (hx : deg E x = 1) (hxV : x ∈ V)
    (hF : F ⊆ E) (hq : InQ F) (hv : verts F ⊆ V)
    (ht : 3 * V.card + F.card ≤ 9 * τ F) : False := by
  have hb := bound hq
  have hc := Finset.card_le_card hv
  have he := Finset.eq_of_subset_of_card_le hv (by omega)
  have hxF : x ∈ verts F := he.symm ▸ hxV
  obtain ⟨e,he,hxe⟩ := mem_verts.mp hxF
  have hpos : 0 < deg F x := Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hxe⟩⟩
  have hle : deg F x ≤ deg E x := by
    unfold deg
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ hF
  exact tight_no_leaf bound prop4 hq (by omega) x (by omega)

/-- In a system of gap three, a leaf and slack at most one force an
embedded block with no additional edge incident to its interior. -/
theorem slack_leaf_intact (hq : InQ E) (hv : verts E ⊆ V)
    (hgap : V.card = E.card + 3) (hleaf : ∃ x, deg E x = 1)
    (hs : 3 * V.card + E.card ≤ 9 * τ E + 1) :
    ∃ (t : Fin 3) (g : Fin 9 → ℕ), Function.Injective g ∧
      Block.edges g t ⊆ E ∧ Inc E (Block.inside g) = Block.edges g t := by
  obtain ⟨x,hx⟩ := hleaf
  obtain ⟨e,he,hxe,_⟩ := unique_edge hx
  have hxV := hv (subset_verts he hxe)
  have hvc := Finset.card_le_card hv
  have hj : Joined E := by
    intro F hF hfn hgn hd
    have hgf := hq.gap _ hF hfn
    have hgg := hq.gap _ Finset.sdiff_subset hgn
    have hsplit := split_verts hF hd
    have hm := Finset.card_sdiff_add_card_eq_card hF
    omega
  have hc : Critical E := by
    intro f hf
    by_contra hlt
    have hsub := Finset.erase_subset f E
    have hm := Finset.card_erase_add_one hf
    exact no_tight_subleaf bound prop4 hx hxV hsub (hq.mono hsub)
      ((verts_mono hsub).trans hv) (by omega)
  have hp : Piece E := ⟨⟨e,he⟩,hq.clean,hc,hj⟩
  have hl : 0 < L E E := by
    rcases (prop4 E E hq.admiss hp).bound with h|h
    · unfold excess pot potOn at h
      rw [hq.bill] at h
      omega
    · exact False.elim (pair_no_leaf hq h.2.2 x hx)
  obtain ⟨I,hfit,hcred⟩ := live_iff.mp hl
  have hsmall := hfit.small hcred
  obtain ⟨t,g,hg,hb,rfl⟩ := hfit
  have hb' : Block.edges g t ⊆ E := hb.trans Finset.inter_subset_left
  have hr := Block.removable hg hb'
  refine ⟨t,g,hg,hb', (Finset.eq_of_subset_of_card_le hr.contact ?_).symm⟩
  by_contra hlarge
  have h6 := hr.six
  have h7 := hr.seven
  have hd := drop_three hq.clean hr hsmall
  have hrem := Finset.card_sdiff_add_card_eq_card (hr.used.trans hv)
  have hm := inc_card_add_del E (Block.inside g)
  have hx' := Finset.mem_sdiff.mpr ⟨hxV,outside hg hb' hx⟩
  have hsub := del_subset E (Block.inside g)
  exact no_tight_subleaf bound prop4 hx hx' hsub (hq.mono hsub) (ground_del hv _) (by omega)

end Descent
