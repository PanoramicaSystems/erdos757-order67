import Leaf

/-!
# Routing at most four additional requests to a minimum transversal

A request is a set to be hit. Two requests can always be met on a tight
family if each sees its support. For at most four, a capacity condition on
requests confined to one component suffices. No size or linearity assumption
is imposed on the requests themselves.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

namespace RouteProof

variable {F R A B U V : Family ℕ}

/-- No component is the sole place to meet more than two requests. -/
def Capacity (F R : Family ℕ) : Prop :=
  ∀ C ⊆ F, C.Nonempty → Joined C → Disjoint (verts C) (verts (F \ C)) →
    ∀ P ⊆ R, (∀ e ∈ P, Disjoint e (verts (F \ C))) → P.card ≤ 2

/-- Realize up to two requests by choosing one point in each. -/
theorem route_two (hc : Clean F) (hp : PairCompatible F) (size : R.card ≤ 2)
    (meet : ∀ e ∈ R, (e ∩ verts F).Nonempty) :
    ∃ T, Minimum F T ∧ IsTransversal R T := by
  rcases R.eq_empty_or_nonempty with h | ⟨e, he⟩
  · obtain ⟨T, ht⟩ := hc.opt
    exact ⟨T, ht, by intro f hf; simp [h] at hf⟩
  obtain ⟨x, hx⟩ := meet e he
  obtain ⟨hxe, hxF⟩ := Finset.mem_inter.mp hx
  have hcard := Finset.card_erase_add_one he
  rcases (R.erase e).eq_empty_or_nonempty with h | ⟨f, hf⟩
  · obtain ⟨T, ht, hxt, _⟩ := hp x hxF x hxF
    refine ⟨T, ht, ?_⟩
    intro g hg
    have ge : g = e := by
      by_contra hne
      have hmem := Finset.mem_erase.mpr ⟨hne, hg⟩
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
    subst g
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe, hxt⟩⟩
  · obtain ⟨y, hy⟩ := meet f (Finset.mem_erase.mp hf).2
    obtain ⟨hyf, hyF⟩ := Finset.mem_inter.mp hy
    obtain ⟨T, ht, hxt, hyt⟩ := hp x hxF y hyF
    refine ⟨T, ht, ?_⟩
    intro g hg
    by_cases ge : g = e
    · subst g
      exact ⟨x, Finset.mem_inter.mpr ⟨hxe, hxt⟩⟩
    · have gf := Finset.card_le_one_iff.mp (show (R.erase e).card ≤ 1 by omega)
        (Finset.mem_erase.mpr ⟨ge, hg⟩) hf
      subst g
      exact ⟨y, Finset.mem_inter.mpr ⟨hyf, hyt⟩⟩

/-- A request missing A has exactly the same possible components in B
as it did before the support of A was set aside. -/
private theorem inherited (eq : F = A ∪ B) (hd : Disjoint (verts A) (verts B))
    (cap : Capacity F R) : Capacity B (del R (verts A)) := by
  subst F
  intro C sub ne joined sep P psub pmiss
  have lift : ∀ Z : Finset ℕ, Disjoint Z (verts A) → Disjoint Z (verts (B \ C)) →
      Disjoint Z (verts ((A ∪ B) \ C)) := by
    intro Z da db
    apply Finset.disjoint_left.mpr
    intro z hz hmem
    obtain ⟨e, he, hze⟩ := mem_verts.mp hmem
    obtain ⟨heu, hne⟩ := Finset.mem_sdiff.mp he
    rcases Finset.mem_union.mp heu with ha | hb
    · exact Finset.disjoint_left.mp da hz (subset_verts ha hze)
    · exact Finset.disjoint_left.mp db hz
        (subset_verts (Finset.mem_sdiff.mpr ⟨hb, hne⟩) hze)
  refine cap C (sub.trans Finset.subset_union_right) ne joined
    (lift _ (hd.symm.mono_left (verts_mono sub)) sep) P
    (psub.trans (del_subset _ _)) ?_
  exact fun e he => lift _ (mem_del.mp (psub he)).2 (pmiss e he)

/-- Independent minimum transversals combine without a loss. -/
private theorem combine (q : InQ F) (eq : F = A ∪ B)
    (hd : Disjoint (verts A) (verts B)) (rs : R = U ∪ V)
    (left : ∃ T, Minimum A T ∧ IsTransversal U T)
    (right : ∃ T, Minimum B T ∧ IsTransversal V T) :
    ∃ T, Minimum F T ∧ IsTransversal R T := by
  subst F R
  obtain ⟨S, hs, hu⟩ := left
  obtain ⟨T, ht, hv⟩ := right
  refine ⟨S ∪ T, ⟨hs.1.union ht.1, ?_⟩, hu.union hv⟩
  rw [Finset.card_union_of_disjoint (hd.mono hs.sub ht.sub), hs.2, ht.2,
    tau_add (q.clean.mono Finset.subset_union_left) (q.clean.mono Finset.subset_union_right) hd]

private theorem meets_inc (sub : U ⊆ Inc R (verts A)) :
    ∀ e ∈ U, (e ∩ verts A).Nonempty := by
  intro e he
  obtain ⟨z, hz, hv⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp (sub he)).2
  exact ⟨z, Finset.mem_inter.mpr ⟨hz, hv⟩⟩

/-- When both sides see at least two requests, allocate exactly two to A.
Start with all requests missing B, then fill any remaining places. -/
private theorem split_four {S : Family ℕ} (h : S = A ∪ B) (size : S.card ≤ 4)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    ∃ U V : Family ℕ, S = U ∪ V ∧ U ⊆ A ∧ V ⊆ B ∧ U.card ≤ 2 ∧ V.card ≤ 2 := by
  have bs : B ⊆ S := h.symm ▸ Finset.subset_union_right
  have small := Finset.card_sdiff_add_card_eq_card bs
  have forced : S \ B ⊆ A := by
    intro e he
    obtain ⟨hs, hnb⟩ := Finset.mem_sdiff.mp he
    rw [h] at hs
    exact (Finset.mem_union.mp hs).resolve_right hnb
  obtain ⟨U, hf, hu, sz⟩ := Finset.exists_subsuperset_card_eq forced (by omega) ha
  have us : U ⊆ S := by rw [h]; exact hu.trans Finset.subset_union_left
  have count := Finset.card_sdiff_add_card_eq_card us
  refine ⟨U, S \ U, (Finset.union_sdiff_of_subset us).symm, hu, ?_, sz.le, by omega⟩
  intro e he
  obtain ⟨hs, hnu⟩ := Finset.mem_sdiff.mp he
  by_contra hnb
  exact hnu (hf (Finset.mem_sdiff.mpr ⟨hs, hnb⟩))

private theorem visible (eq : F = A ∪ B) (meet : ∀ e ∈ R, (e ∩ verts F).Nonempty) :
    R = Inc R (verts A) ∪ Inc R (verts B) := by
  subst F
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨z, hz⟩ := meet e he
    obtain ⟨hze, hzF⟩ := Finset.mem_inter.mp hz
    rw [verts_union] at hzF
    rcases Finset.mem_union.mp hzF with ha | hb
    · exact Finset.mem_union_left _ (mem_inc.mpr ⟨he, Finset.not_disjoint_iff.mpr ⟨z, hze, ha⟩⟩)
    · exact Finset.mem_union_right _ (mem_inc.mpr ⟨he, Finset.not_disjoint_iff.mpr ⟨z, hze, hb⟩⟩)
  · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Route all requests that see A to A, then solve only the requests
that entirely miss its support in the remaining family. -/
private theorem sparse_side (q : InQ F) (eq : F = A ∪ B) (hd : Disjoint (verts A) (verts B))
    (pa : PairCompatible A) (size : R.card ≤ 4) (meet : ∀ e ∈ R, (e ∩ verts F).Nonempty)
    (cap : Capacity F R) (small : (Inc R (verts A)).card ≤ 2)
    (other : ∀ S : Family ℕ, S.card ≤ 4 → (∀ e ∈ S, (e ∩ verts B).Nonempty) →
      Capacity B S → ∃ T, Minimum B T ∧ IsTransversal S T) :
    ∃ T, Minimum F T ∧ IsTransversal R T := by
  have rs : R = Inc R (verts A) ∪ del R (verts A) := by
    ext e
    rw [Finset.mem_union, mem_inc, mem_del]
    tauto
  have sub : A ⊆ F := eq.symm ▸ Finset.subset_union_left
  refine combine q eq hd rs (route_two (q.clean.mono sub) pa small
    (meets_inc (Finset.Subset.refl _))) (other _
      ((Finset.card_le_card (del_subset _ _)).trans size) ?_ (inherited eq hd cap))
  apply meets_inc (R := R)
  intro e he
  obtain ⟨her, hdis⟩ := mem_del.mp he
  have hm := visible eq meet ▸ her
  exact (Finset.mem_union.mp hm).resolve_left fun ha => (mem_inc.mp ha).2 hdis

variable (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
  (p4 : PropFour ℕ)

include bd p4

private theorem solve (q : InQ F) (tight : 3 * (verts F).card + F.card = 9 * τ F)
    (size : R.card ≤ 4) (meet : ∀ e ∈ R, (e ∩ verts F).Nonempty) (cap : Capacity F R) :
    ∃ T, Minimum F T ∧ IsTransversal R T := by
  induction hm : F.card using Nat.strong_induction_on generalizing F R with
  | _ n ih =>
    rcases F.eq_empty_or_nonempty with h | hne
    · obtain ⟨T, ht⟩ := q.clean.opt
      refine ⟨T, ht, ?_⟩
      intro e he
      have hit := meet e he
      simp [h, verts] at hit
    by_cases hj : Joined F
    · have small : R.card ≤ 2 := by
        refine cap F (Finset.Subset.refl _) hne hj ?_ R (Finset.Subset.refl _) ?_
        · simp [verts]
        · intro e _
          simp [verts]
      exact route_two q.clean (tight_pair bd p4 q tight.le) small meet
    unfold Joined at hj
    push Not at hj
    obtain ⟨A, hA, neA, neB, hd⟩ := hj
    have hB : F \ A ⊆ F := Finset.sdiff_subset
    have qa := q.mono hA
    have qb := q.mono hB
    have ba := bd qa
    have bb := bd qb
    have eq := Finset.union_sdiff_of_subset hA
    have nv := LeafProof.split_verts hA hd
    have cost := tau_add qa.clean qb.clean hd
    rw [eq] at cost
    have total := Finset.card_sdiff_add_card_eq_card hA
    have posA := Finset.card_pos.mpr neA
    have posB := Finset.card_pos.mpr neB
    have ta : 3 * (verts A).card + A.card = 9 * τ A := by omega
    have tb : 3 * (verts (F \ A)).card + (F \ A).card = 9 * τ (F \ A) := by omega
    have pa := tight_pair bd p4 qa ta.le
    have pb := tight_pair bd p4 qb tb.le
    by_cases smallA : (Inc R (verts A)).card ≤ 2
    · refine sparse_side q eq.symm hd pa size meet cap smallA ?_
      intro S ss sm sc
      exact ih (F \ A).card (by omega) qb tb ss sm sc rfl
    by_cases smallB : (Inc R (verts (F \ A))).card ≤ 2
    · have rev := eq.symm.trans (Finset.union_comm A (F \ A))
      refine sparse_side q rev hd.symm pb size meet cap smallB ?_
      intro S ss sm sc
      exact ih A.card (by omega) qa ta ss sm sc rfl
    obtain ⟨U, V, rs, hu, hv, su, sv⟩ :=
      split_four (visible eq.symm meet) size (by omega) (by omega)
    exact combine q eq.symm hd rs
      (route_two qa.clean pa su (meets_inc hu)) (route_two qb.clean pb sv (meets_inc hv))

end RouteProof

/-- A tight family has a minimum transversal meeting up to four additional
requests, provided each request sees the support and no component is the
only possible destination of more than two requests. -/
theorem route_four {F R : Family ℕ} (q : InQ F)
    (tight : 3 * (verts F).card + F.card = 9 * τ F)
    (bd : ∀ {G : Family ℕ}, InQ G → 9 * τ G ≤ 3 * (verts G).card + G.card)
    (p4 : PropFour ℕ) (size : R.card ≤ 4) (meet : ∀ e ∈ R, (e ∩ verts F).Nonempty)
    (cap : ∀ A ⊆ F, A.Nonempty → Joined A → Disjoint (verts A) (verts (F \ A)) →
      ∀ P ⊆ R, (∀ e ∈ P, Disjoint e (verts (F \ A))) → P.card ≤ 2) :
    ∃ T, Minimum F T ∧ IsTransversal R T :=
  RouteProof.solve bd p4 q tight size meet cap

end Descent
