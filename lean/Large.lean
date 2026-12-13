import Charge

/- Large contact theorem relative solely to tight orders and their leaves.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H F C W D : System ℝ} {x y : ℝ}

def TightSizeInput : Prop :=
  ∀ K : System ℝ, Admissible K → Connected K → (verts K).card ≤ 67 →
    slack K = 0 → (verts K).card ≤ 25

theorem component_nonneg (a : Admissible H) (hc : C ∈ comps H) : 0 ≤ slack C :=
  (a.sub (isClosedIn_of_mem_comps hc).1).nn

theorem component_slack (a : Admissible H) (hc : C ∈ comps H) : slack C ≤ slack H :=
  (Finset.single_le_sum (fun _ h => component_nonneg a h) hc).trans (add_slack a.ha).le

theorem component_tight (a : Admissible H) (hb : slack H = 0) (hc : C ∈ comps H) :
    slack C = 0 := le_antisymm ((component_slack a hc).trans hb.le) (component_nonneg a hc)

noncomputable def cap (C : System ℝ) := if (verts C).card ≤ 10 then (1:ℕ) else 2

theorem cap_pos (C : System ℝ) : 1 ≤ cap C := by unfold cap; split <;> omega

theorem cap_prescribe (hl : TightLeafInput) (a : Admissible C) (c : Connected C)
    (hb : slack C = 0) (hn : (verts C).card ≤ 67) :
    ∀ X ⊆ verts C, X.card ≤ cap C → CanPrescribe C X := by
  intro X hx hh
  rcases X.eq_empty_or_nonempty with he|he
  · obtain ⟨T,hT,_⟩ := exists_tauSet a.ha.edges_nonempty
    exact ⟨T,hT,by simp [he]⟩
  by_cases h1 : X.card = 1
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
    exact prescribe_singleton_iff.mpr
      (available a.ha a.hs (by omega) (hx (Finset.mem_singleton_self p)))
  have hk := he.card_pos
  unfold cap at hh
  split at hh
  · omega
  rename_i hbig
  obtain ⟨p,q,_,rfl⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
  refine prescribe_pair_iff.mpr ?_
  intro h
  have hleaf := (tight_inc a c hb (hx (by simp)) (hx (by simp)) h).2
  have ex : ∃ f, deg C f = 1 := hleaf.elim (fun h => ⟨p,h⟩) (fun h => ⟨q,h⟩)
  have := hl C a c hn hb ex
  omega

theorem cap_total (hs : TightSizeInput) (a : Admissible F) (hb : slack F = 0)
    (hlo : 26 ≤ (verts F).card) (hhi : (verts F).card ≤ 67) :
    3 ≤ ∑ C ∈ comps F, cap C := by
  have h : ∑ C ∈ comps F, 2*(verts C).card ≤ ∑ C ∈ comps F, 25*cap C := by
    apply Finset.sum_le_sum
    intro C hc
    have sub := (isClosedIn_of_mem_comps hc).1
    have hn := hs C (a.sub sub) (connected_component a.ha hc)
      ((Finset.card_le_card (verts_mono sub)).trans hhi) (component_tight a hb hc)
    unfold cap
    split <;> omega
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_card_verts_comps a.ha.edges_nonempty] at h
  omega

theorem meet_two_internal (a : Admissible H)
    (cf : C ⊆ F) (fh : F ⊆ H) (c : Connected C) (hb : slack C = 0)
    (hd : (verts H \ verts F).card ≤ 2)
    (hw : W ⊆ linkDemands H F) (h2 : W.card = 2) (hv : verts W ⊆ verts C) :
    CanMeet C W := by
  have ac := a.sub (cf.trans fh)
  obtain ⟨P,Q,hne,rfl⟩ := Finset.card_eq_two.mp h2
  have hP := hw (show P ∈ ({P,Q} : System ℝ) by simp)
  have hQ := hw (show Q ∈ ({P,Q} : System ℝ) by simp)
  have hP' := (linkDemands_nonempty a.ha hd P hP).card_pos
  have hQ' := (linkDemands_nonempty a.ha hd Q hQ).card_pos
  have haveTwo : ∀ {U V : Finset ℝ}, U ∈ linkDemands H F → V ∈ linkDemands H F →
      verts ({U,V} : System ℝ) ⊆ verts C → 2 ≤ U.card → CanMeet C {U,V} := by
    intro U V hU hV hv hu
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hu
    obtain ⟨z,hz⟩ := linkDemands_nonempty a.ha hd V hV
    have hp' := hv (mem_verts_of_mem (show U ∈ ({U,V} : System ℝ) by simp) hp)
    have hq' := hv (mem_verts_of_mem (show U ∈ ({U,V} : System ℝ) by simp) hq)
    have hz' := hv (mem_verts_of_mem (show V ∈ ({U,V} : System ℝ) by simp) hz)
    have nadj : ¬ (adjGraph C).Adj p q := by
      intro had
      obtain ⟨h,e,he,hpe,hqe⟩ := adj_iff_incident.mp had
      exact linkDemands_nonadj a.ha fh hU hp hq
        (adj_iff_incident.mpr ⟨h,e,cf he,hpe,hqe⟩)
    have pick : ¬ Incomp C z p ∨ ¬ Incomp C z q := by
      by_contra! h
      exact tool_tight ac c hb z hz' p hp' q hq' hpq nadj h.1 h.2
    obtain ⟨T,hT,ht⟩ := canMeet_single_pair pick
    refine ⟨T,hT,?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · obtain ⟨v,hv⟩ := ht {p,q} (by simp)
      obtain ⟨hv,htv⟩ := Finset.mem_inter.mp hv
      refine ⟨v,Finset.mem_inter.mpr ⟨?_,htv⟩⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption
    · rw [Finset.mem_singleton] at he
      obtain ⟨v,hv⟩ := ht {z} (by simp)
      obtain ⟨hv,htv⟩ := Finset.mem_inter.mp hv
      simp only [Finset.mem_singleton] at hv
      exact ⟨v,Finset.mem_inter.mpr ⟨by rw [he,hv]; exact hz,htv⟩⟩
  by_cases h : 2 ≤ P.card
  · exact haveTwo hP hQ hv h
  have hQ2 : 2 ≤ Q.card := by
    by_contra hn
    exact hne (linkDemands_unique_singleton a.ha hd hP hQ (by omega) (by omega))
  rw [Finset.pair_comm]
  rw [Finset.pair_comm] at hv
  exact haveTwo hQ hP hv hQ2

theorem three_links_meet (hl : TightLeafInput) (hs : TightSizeInput)
    (a : Admissible H) (c : Connected H) (fh : F ⊂ H) (hb : slack F = 0)
    (hlo : 26 ≤ (verts F).card) (hhi : (verts F).card ≤ 67)
    (hd : (verts H \ verts F).card ≤ 2) (hn : (linkDemands H F).card ≤ 3) :
    CanMeet F (linkDemands H F) := by
  have af := a.sub fh.1
  have hcap : ∀ C ∈ comps F, ∀ X ⊆ verts C, X.card ≤ cap C → CanPrescribe C X := by
    intro C hc
    have sub := (isClosedIn_of_mem_comps hc).1
    exact cap_prescribe hl (af.sub sub) (connected_component af.ha hc)
      (component_tight af hb hc) ((Finset.card_le_card (verts_mono sub)).trans hhi)
  have hall := cap_total hs af hb hlo hhi
  by_contra bad
  have fail : ¬∀ W ⊆ linkDemands H F, W.card ≤ ∑ K ∈ W.biUnion (meetingPieces F), cap K :=
    fun h => bad (canMeet_of_capacity af.ha _ hcap h)
  push Not at fail
  obtain ⟨W,hw,hlt⟩ := fail
  have hwc := (Finset.card_le_card hw).trans hn
  have hwne := Finset.card_pos.mp (show 0 < W.card by omega)
  have vertsSub : verts W ⊆ verts F := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
    obtain ⟨f,_,rfl⟩ := linkDemands_mem.mp (hw he)
    exact (Finset.mem_inter.mp hxe).2
  have hcount : (W.biUnion (meetingPieces F)).card ≤
      ∑ K ∈ W.biUnion (meetingPieces F), cap K := by
    simpa using (Finset.sum_le_sum (s:= W.biUnion (meetingPieces F)) (fun C _ => cap_pos C))
  have hpos : 0 < (W.biUnion (meetingPieces F)).card := by
    obtain ⟨e,he⟩ := hwne
    obtain ⟨C,hc⟩ := meetingPieces_nonempty (linkDemands_nonempty a.ha hd e (hw he))
      (Finset.Subset.trans (edge_subset_verts he) vertsSub)
    exact Finset.card_pos.mpr ⟨C,Finset.mem_biUnion.mpr ⟨e,he,hc⟩⟩
  have h2 : W.card = 2 := by
    by_contra h
    have heq := Finset.eq_of_subset_of_card_le hw (by omega)
    rw [heq] at hlt
    have hc := Finset.Subset.antisymm (meetingFamily_subset F _) (connected_meeting_links c fh)
    rw [hc] at hlt
    exact (Nat.not_lt.mpr (hn.trans hall)) hlt
  obtain ⟨C,heq⟩ := Finset.card_eq_one.mp
    (show (W.biUnion (meetingPieces F)).card = 1 by omega)
  have hc := meetingFamily_subset F W (heq.symm ▸ Finset.mem_singleton_self C)
  have sub := (isClosedIn_of_mem_comps hc).1
  have hvs := verts_subset_meetingFamily vertsSub
  rw [heq,Finset.singleton_biUnion] at hvs
  have vc := connected_component af.ha hc
  have btc := component_tight af hb hc
  obtain ⟨T,hT,hit⟩ := meet_two_internal a sub fh.1 vc btc hd hw h2 hvs
  have small := hs C (af.sub sub) vc ((Finset.card_le_card (verts_mono sub)).trans hhi) btc
  have hne : ¬ comps F ⊆ {C} := by
    intro h
    have hh := Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hc)
    have hv := sum_card_verts_comps af.ha.edges_nonempty
    rw [hh,Finset.sum_singleton] at hv
    omega
  obtain ⟨K,hK⟩ := Finset.sdiff_nonempty.mpr hne
  obtain ⟨hK,hK'⟩ := Finset.mem_sdiff.mp hK
  obtain ⟨e,he,hke⟩ := Finset.mem_biUnion.mp (connected_meeting_links c fh hK)
  have hew : e ∉ W := fun h => hK' (heq ▸ Finset.mem_biUnion.mpr ⟨e,h,hke⟩)
  have hD : insert e W = linkDemands H F :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨he,hw⟩)
      (by rw [Finset.card_insert_of_notMem hew]; omega)
  obtain ⟨x,hx⟩ := (mem_meetingPieces.mp hke).2
  obtain ⟨hxe,hxK⟩ := Finset.mem_inter.mp hx
  have ak := af.sub (isClosedIn_of_mem_comps hK).1
  have bk := component_tight af hb hK
  obtain ⟨U,hU,hxu⟩ := available ak.ha ak.hs (by omega) hxK
  let req : System ℝ → System ℝ := fun A =>
    if A = C then W else if A = K then {e} else ∅
  apply bad
  apply canMeet_of_piece_meet af.ha req
  · intro A hA
    by_cases ha : A=C
    · subst A; simpa [req] using (show CanMeet C W from ⟨T,hT,hit⟩)
    by_cases hk : A=K
    · subst A
      simp only [req,ite_eq_right ha]
      exact ⟨U,hU,fun f hf => by
        rw [Finset.mem_singleton.mp hf]; exact ⟨x,Finset.mem_inter.mpr ⟨hxe,hxu⟩⟩⟩
    simp only [req,ite_eq_right ha,ite_eq_right hk]
    obtain ⟨V,hV,_⟩ := exists_tauSet (af.ha.mono (isClosedIn_of_mem_comps hA).1).edges_nonempty
    exact ⟨V,hV,by simp [IsTransversal]⟩
  · intro f hf
    rw [← hD] at hf
    rcases Finset.mem_insert.mp hf with hf|hf
    · subst f
      exact ⟨K,hke,by simp [req,Finset.mem_singleton.mpr.mt hK']⟩
    obtain ⟨A,hA⟩ := meetingPieces_nonempty (linkDemands_nonempty a.ha hd f (hw hf))
      (Finset.Subset.trans (edge_subset_verts hf) vertsSub)
    have eq : A = C := Finset.mem_singleton.mp (heq ▸ Finset.mem_biUnion.mpr ⟨f,hf,hA⟩)
    exact ⟨A,hA,by simp [req,eq,hf]⟩

#print axioms cap_prescribe
#print axioms three_links_meet

theorem incompatible_loss_le_two (hl : TightLeafInput) (hs : TightSizeInput)
    (a : Admissible H) (c : Connected H) (hb : slack H = 1)
    (lo : 28 ≤ (verts H).card) (hi : (verts H).card ≤ 67)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ii : Incomp H x y) :
    (H \ del H {x,y}).card ≤ 2 := by
  have hne := (available a.ha a.hs (by omega) hx).ne_of_incomp ii
  have xy : ({x,y} : Finset ℝ) ⊆ verts H :=
    Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
  have v := card_verts_eq_del xy
  rw [Finset.card_pair hne] at v
  have l := two_loss a hx hy hne ii
  have m := (a.sub (del_subset H {x,y})).nn
  by_contra! hn
  have ht : slack (del H {x,y}) = 0 := by omega
  have hd := removed_count xy
  rw [Finset.card_pair hne] at hd
  have sub := del_ssubset xy (by simp)
  have hcount : (linkDemands H (del H {x,y})).card ≤ 3 :=
    Finset.card_image_le.trans (by omega)
  have meet := three_links_meet hl hs a c sub ht (by omega) (by omega) (by omega) hcount
  have := meet.tau_le
  have := proper_drop a.ha a.hs hb.le sub
  omega

theorem large_contact (hl : TightLeafInput) (hs : TightSizeInput) : LargeInput := by
  intro H a c hb lo hi p hp q hq ii
  have loss := incompatible_loss_le_two hl hs a c hb lo (by omega) hp hq ii
  have av := available a.ha a.hs (by omega) hp
  have d := pair_loss_le a.ha (av.ne_of_incomp ii)
  have dp := one_le_deg hp
  have dq := one_le_deg hq
  have leaf : ∀ x ∈ verts H, deg H x = 1 → x ∈ clean H := by
    classical
    intro x hx dx
    refine Finset.mem_filter.mpr ⟨hx,dx,?_⟩
    intro y had
    obtain ⟨hne,e,he,hxe,hye⟩ := adj_iff_incident.mp had
    have hy := mem_verts_of_mem he hye
    have h := incompatible_loss_le_two hl hs a c hb lo (by omega) hx hy
      (leaf_incomp dx he hxe hye hne)
    have dxy := pair_loss_le a.ha hne
    have := corner_lower a (cut_free a.ha a.hs hb.le c) (not_single a.ha hb) dx he hxe hye hne
    omega
  rcases (show deg H p = 1 ∨ deg H q = 1 by omega) with h|h
  · exact Or.inl (leaf p hp h)
  · exact Or.inr (leaf q hq h)

#check @large_contact
#print axioms incompatible_loss_le_two
#print axioms large_contact
end PA757.Review
