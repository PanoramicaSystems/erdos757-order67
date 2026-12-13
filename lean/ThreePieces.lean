module

public import CubicHall
public import ThreeAssign

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The remaining assignment on three pieces in the connected-deletion proof.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W A B : System α} {b : α → ℕ}
  {e f g j : Finset α} {x y : α}

/-- Local input to the connected-deletion argument. -/
structure JoinTools (H F D : System α) : Prop where
  two : ∀ C ∈ comps F, ∀ e ∈ D, ∀ f ∈ D, e ≠ f →
    e ⊆ verts C → f ⊆ verts C → CanMeet C {e,f}
  single : ∀ C ∈ comps F, U C ≤ 2 → ∀ e ∈ D, e ⊆ verts C →
    ∀ j ∈ H \ F, (j ∩ verts C).Nonempty → CanMeet C {j,e}
  triangle : ∀ C ∈ comps F, U C ≤ 1 → ∀ j ∈ H \ F, (j ∩ verts C).Nonempty →
    ∀ e ∈ D, ∀ f ∈ D, (e ∩ verts C).Nonempty → (f ∩ verts C).Nonempty →
      CanMeet C {j,e} ∨ CanMeet C {j,f} ∨ CanMeet C {e,f}

theorem canMeet_of_compatible (hne : ¬ Incomp C x y) (hx : x ∈ e) (hy : y ∈ f) :
    CanMeet C {e,f} := by
  unfold Incomp at hne
  push Not at hne
  obtain ⟨T,ht,hxT,hyT⟩ := hne
  refine ⟨T,ht,fun g hg => ?_⟩
  rw [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact ⟨x,Finset.mem_inter.mpr ⟨hx,hxT⟩⟩
  · exact ⟨y,Finset.mem_inter.mpr ⟨hy,hyT⟩⟩

theorem PieceCaps.accept_one (h : PieceCaps F b)
    (hc : C ∈ comps F) (hm : (e ∩ verts C).Nonempty) :
    CanMeet C {e} := by
  apply canMeet_of_prescribe (h.prescribe C hc)
  · intro g hg
    rwa [Finset.mem_singleton.mp hg]
  · rw [Finset.card_singleton]; exact pieceCapacity_pos C

theorem meet_three_components (ha : InA F) (hp : (comps F).card = 3)
    (ha' : A ∈ comps F) (hb : B ∈ comps F) (hc : C ∈ comps F)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hd : ∀ i ∈ D, i = e ∨ i = f ∨ i = g ∨ i = j)
    (hea : CanMeet A {e,f}) (hgb : CanMeet B {g}) (hjc : CanMeet C {j}) :
    CanMeet F D := by
  have hs : ({A,B,C} : Finset (System α)) ⊆ comps F := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,ha',hb,hc]
  have heq := (Finset.eq_of_subset_of_card_le hs
    (by rw [hp]; simp [hab,hac,hbc])).symm
  obtain ⟨TA,htA,hTA⟩ := hea
  obtain ⟨TB,htB,hTB⟩ := hgb
  obtain ⟨TC,htC,hTC⟩ := hjc
  let T := TA ∪ (TB ∪ TC)
  have hAs : TA ⊆ T := Finset.subset_union_left
  have hBs : TB ⊆ T := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have hCs : TC ⊆ T := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  have hF : IsTransversal F T := by
    have hu := biUnion_comps ha.edges_nonempty
    rw [heq] at hu
    simp only [Finset.biUnion_insert,Finset.singleton_biUnion,id_eq] at hu
    rw [← hu]
    exact transversal_union htA.1 (transversal_union htB.1 htC.1)
  have ht : T.card ≤ tau F := by
    rw [tau_eq_sum_comps ha.edges_nonempty,heq,
      Finset.sum_insert (by simp [hab,hac]), Finset.sum_pair hbc,
      ← htA.2, ← htB.2, ← htC.2]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  refine ⟨T,⟨hF,ht.antisymm (tau_le_card hF)⟩,fun i hi => ?_⟩
  rcases hd i hi with rfl|rfl|rfl|rfl
  · exact isTransversal_mono hAs hTA _ (Finset.mem_insert_self _ _)
  · exact isTransversal_mono hAs hTA _ (by simp)
  · exact isTransversal_mono hBs hTB _ (by simp)
  · exact isTransversal_mono hCs hTC _ (by simp)

theorem three_potential {G : System α} (ha : InA G) (hc : (comps G).card = 3)
    (hs : U G ≤ 4) (hn : ∀ C ∈ comps G, 1 ≤ U C) :
    (∀ C ∈ comps G, U C ≤ 2) ∧
      (∀ A ∈ comps G, ∀ B ∈ comps G, A ≠ B → U A ≤ 1 ∨ U B ≤ 1) := by
  have h : ∀ A ∈ comps G, ∀ B ∈ comps G, A ≠ B → U A + U B ≤ 3 := by
    intro A hA B hB hab
    obtain ⟨C,hC,hac,hbc,hP⟩ := card_three_last hc hA hB hab
    have := hn C hC
    have ht := sum_U_comps ha
    rw [hP,Finset.sum_insert (by simp [hab,hac]),Finset.sum_pair hbc] at ht
    omega
  constructor
  · intro A hA
    obtain ⟨B,hB,_,_,hab,-⟩ := card_three_rest hc hA
    have := hn B hB
    have := h A hA B hB hab
    omega
  · intro A hA B hB hab
    have := h A hA B hB hab
    omega

theorem one_each_of_sum_eq_card {β : Type*} [DecidableEq β]
    {P : Finset β} {f : β → ℕ}
    (hs : (∑ i ∈ P, f i) = P.card) (hp : ∀ i ∈ P, 1 ≤ f i) :
    ∀ i ∈ P, f i = 1 := by
  intro i hi
  have h1 := Finset.sum_erase_add P f hi
  have h2 : (P.erase i).card ≤ ∑ j ∈ P.erase i, f j := by
    simpa using Finset.sum_le_sum (s := P.erase i) (f := fun _ => (1 : ℕ))
      (g := f) (fun j hj => hp j (Finset.mem_erase.mp hj).2)
  have h3 := Finset.card_erase_add_one hi
  have h4 := hp i hi
  omega

theorem subset_of_only_at (hv : e ⊆ verts F)
    (ho : OnlyAt (comps F) (fun C f => (f ∩ verts C).Nonempty) C e) :
    e ⊆ verts C := by
  intro x hx
  have hxc := mem_verts_compOf (hv hx)
  have hc : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hv hx,rfl⟩
  have he : compOf F x = C := by
    by_contra hn
    exact ho _ hc hn ⟨x, Finset.mem_inter.mpr ⟨hx,hxc⟩⟩
  exact he ▸ hxc

namespace JoinState

theorem touch_unique_join (h : JoinState H F D b) (hj : H \ F = {j})
    (hc : C ∈ comps F) : (j ∩ verts C).Nonempty := by
  obtain ⟨e,he,ht⟩ := h.split.join_touches h.conn h.joins hc
  rw [hj,Finset.mem_singleton] at he
  exact he ▸ ht

theorem links_incident (h : JoinState H F D b) (hj : H \ F = {j})
    (hp : (comps F).card = 3) (hc : C ∈ comps F) :
    ∃ e ∈ D, (e ∩ verts C).Nonempty := by
  have hs : (∑ C ∈ comps F, weight C (deg (H \ F))) = (comps F).card := by
    rw [sum_weight_comps h.caps.inA, hp]
    have hv : verts (H \ F) ⊆ verts F := by
      rw [h.split.verts_eq]; exact verts_mono Finset.sdiff_subset
    unfold weight
    rw [sum_deg_over hv, ← sum_deg_card, sum_deg_eq (h.inA.mono Finset.sdiff_subset).1, hj]
    simp
  have he : j ∈ H \ F := by rw [hj]; simp
  have h1 := one_each_of_sum_eq_card hs
    (fun _ hC => weight_deg_pos he (h.touch_unique_join hj hC)) C hc
  have h2 := h.caps.anchors C hc
  by_contra! hn
  have h0 : ∀ x ∈ verts C, b x = 0 := by
    intro x hx
    have hxH := verts_mono (Finset.Subset.trans (isClosedIn_of_mem_comps hc).1 h.split.sub) hx
    by_contra! hne
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (h.full x hxH (Nat.pos_of_ne_zero hne))
    have hnone := hn e he
    exact (show x ∉ e ∩ verts C by simp [hnone]) (Finset.mem_inter.mpr ⟨hxe,hx⟩)
  have h3 : weight C (remark H F b) = weight C (deg (H \ F)) := by
    apply weight_congr
    intro x hx
    rw [remark_apply (verts_mono (isClosedIn_of_mem_comps hc).1 hx),h0 x hx,zero_add]
  omega

theorem low_three (h : JoinState H F D b) (hj : (H \ F).card = 1)
    (hp : (comps F).card = 3) (hk : ∑ C ∈ comps F, pieceCapacity C = 3) :
    (∀ C ∈ comps F, U C ≤ 2) ∧
      (∀ A ∈ comps F, ∀ B ∈ comps F, A ≠ B → U A ≤ 1 ∨ U B ≤ 1) := by
  apply three_potential h.caps.inA hp
  · rw [h.split.U_eq,h.conn.ncomp_eq_one h.inA,ncomp_eq_card_comps,hp,hj]
    have := h.low
    omega
  · intro C hc
    have h1 := one_each_of_sum_eq_card (hk.trans hp.symm)
      (fun C _ => pieceCapacity_pos C) C hc
    have hn := h.caps.nonneg C hc
    unfold pieceCapacity at h1
    split at h1 <;> omega

theorem demand_cases (h : JoinState H F D b) (hj : H \ F = {j})
    (he : e ∈ D) (hf : f ∈ D) (hg : g ∈ D) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    ∀ i ∈ D ∪ (H \ F), i = e ∨ i = f ∨ i = g ∨ i = j := by
  have hs : ({e,f,g} : System α) ⊆ D := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,he,hf,hg]
  have hD := (Finset.eq_of_subset_of_card_le hs
    (by rw [h.count]; simp [hef,heg,hfg])).symm
  intro i hi
  rw [hj,hD] at hi
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hi
  tauto

theorem meet_three (h : JoinState H F D b) (ht : JoinTools H F D)
    (h1 : (H \ F).card = 1) (hp : (comps F).card = 3)
    (hk : ∑ C ∈ comps F, pieceCapacity C = 3) :
    CanMeet F (D ∪ (H \ F)) := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
  obtain ⟨hu,hlow⟩ := h.low_three h1 hp hk
  have hmem : j ∈ H \ F := by rw [hj]; simp
  have hv : ∀ e ∈ D, e ⊆ verts F := by
    intro e he
    rw [h.split.verts_eq]
    exact Finset.Subset.trans (edge_subset_verts he) h.marks.onVerts
  by_contra hn
  apply BlockedThree.impossible (P := comps F) (D := D)
    (R := fun C e => (e ∩ verts C).Nonempty)
    (J := fun C e => CanMeet C {j,e}) (T := fun C e f => CanMeet C {e,f})
    (small := fun C => U C ≤ 1)
  refine ⟨hp,h.count,fun _ hc => h.links_incident hj hp hc,hlow,?_,?_,?_,?_,?_⟩
  · intro C hc e he ho
    exact ht.single C hc (hu C hc) e he (subset_of_only_at (hv e he) ho)
      j hmem (h.touch_unique_join hj hc)
  · intro C hc e he f hf hef ho ho'
    exact ht.two C hc e he f hf hef (subset_of_only_at (hv e he) ho)
      (subset_of_only_at (hv f hf) ho')
  · intro C hc hsmall e he f hf _ hoe hof
    exact ht.triangle C hc hsmall j hmem (h.touch_unique_join hj hc) e he f hf hoe hof
  · intro A ha B hb C hc hab hac hbc e he f hf g hg hef heg hfg hA hB hC
    apply hn
    refine meet_three_components h.caps.inA hp ha hb hc hab hac hbc ?_
      hA (h.caps.accept_one hb hB) (h.caps.accept_one hc hC)
    intro i hi
    have := h.demand_cases hj he hf hg hef heg hfg i hi
    tauto
  · intro A ha B hb hab e he f hf g hg hef heg hfg hA hB
    obtain ⟨C,hc,hac,hbc,-⟩ := card_three_last hp ha hb hab
    exact hn (meet_three_components h.caps.inA hp ha hb hc hab hac hbc
      (h.demand_cases hj he hf hg hef heg hfg) hA (h.caps.accept_one hb hB)
      (h.caps.accept_one hc (h.touch_unique_join hj hc)))

/-- The Hall argument for every nontrivial split, including both kinds
of possible exceptional demand family. -/
theorem meet (h : JoinState H F D b) (ht : JoinTools H F D) : CanMeet H D := by
  apply h.split.meet_of_meet_joins
  by_cases hbig : ∀ W ⊆ D ∪ (H \ F), 3 ≤ W.card →
      W.card ≤ ∑ C ∈ W.biUnion (meetingPieces F), pieceCapacity C
  · let Accept := fun C W => C ∈ comps F → CanMeet C W
    have hv := (h.marks.add_joins h.split).onVerts
    have hopt : ∀ e ∈ D ∪ (H \ F), (meetingPieces F e).Nonempty := by
      intro e he
      apply meetingPieces_nonempty _ (Finset.Subset.trans (edge_subset_verts he) hv)
      exact Finset.card_pos.mp (by rw [h.sizes he]; omega)
    have hlocal : ∀ C, ∀ W ⊆ D ∪ (H \ F), (∀ e ∈ W, C ∈ meetingPieces F e) →
        W.card ≤ pieceCapacity C → Accept C W := by
      intro C W _ ho hk hc
      exact canMeet_of_prescribe (h.caps.prescribe C hc)
        (fun e he => (mem_meetingPieces.mp (ho e he)).2) hk
    have hpair : ∀ W ⊆ D ∪ (H \ F), W.card = 2 → ∀ C, W.biUnion (meetingPieces F) = {C} →
        pieceCapacity C = 1 → Accept C W := by
      intro W hw hw2 C hsole _ hc
      have hvC := verts_subset_meetingFamily (Finset.Subset.trans (verts_mono hw) hv)
      rw [hsole,Finset.singleton_biUnion] at hvC
      have hs : ∀ e ∈ W, e ∈ D ∧ e ⊆ verts C := by
        intro e he
        have hsub := Finset.Subset.trans (edge_subset_verts he) hvC
        exact ⟨(Finset.mem_union.mp (hw he)).resolve_right
          (fun hj => h.split.crosses e hj C hc hsub), hsub⟩
      obtain ⟨e,f,hef,rfl⟩ := Finset.card_eq_two.mp hw2
      obtain ⟨he,hse⟩ := hs e (by simp)
      obtain ⟨hf,hsf⟩ := hs f (by simp)
      exact ht.two C hc e he f hf hef hse hsf
    obtain ⟨a,hfit,hhit⟩ := hall_capacity_pair_exception (meetingPieces F) pieceCapacity
      Accept hopt pieceCapacity_pos hlocal hpair hbig
    exact canMeet_of_piece_meet h.caps.inA a hfit hhit
  · push Not at hbig
    obtain ⟨W,hw,hc,hf⟩ := hbig
    obtain ⟨h1,h2,-,h3⟩ := h.large_obstruction hw hc hf
    exact h.meet_three ht h1 h2 h3

end JoinState
end PA757
