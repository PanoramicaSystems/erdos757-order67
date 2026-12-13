module

public import Capacity

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.

Transferring the capacity lemma back across a splitting. In the zero
excess case, availability is supplied by the induction hypothesis on
tight pieces, without using any further structural lemmas.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F C D W : System α} {b : α → ℕ}
  {M L : ℕ}

/-- Each piece has excess no greater than the total of the original system. -/
theorem Splits.piece_excess_le (hs : Splits H b F) (ha : InA H)
    (hn : ∀ C ∈ comps F, 0 ≤ U C) (hc : C ∈ comps F) :
    U C ≤ Excess H b := by
  have hle : ∀ C ∈ comps F, U C ≤ Excess C (remark H F b) := by
    intro B hB
    have h2 := (hs.sufficient.component hB).two_le_weight
    rw [ncomp_of_mem_comps hB, weight_restrictMarks] at h2
    rw [Excess_eq, ncomp_of_mem_comps hB]
    omega
  have hs' := hs.excess_le
  rw [← sum_Excess_comps (ha.mono hs.sub)] at hs'
  exact (hle C hc).trans ((Finset.single_le_sum
    (fun B hB => (hn B hB).trans (hle B hB)) hc).trans hs')

theorem Splits.canMeet_pairs (hs : Splits H b F) (ha : InA H)
    (hc : PieceCaps F (remark H F b)) (he : Excess H b ≤ 2)
    (hm : UsesMarks H b D) (hp : ∀ e ∈ D, 2 ≤ e.card) :
    CanMeet H D := by
  apply hs.meet_of_meet_joins
  apply hc.canMeet_pairs (hs.excess_le.trans he) (hm.add_joins hs)
  intro e hh
  rcases Finset.mem_union.mp hh with hd | hj
  · exact hp e hd
  · rw [ha.1.card3 e (Finset.mem_sdiff.mp hj).1]; decide

theorem Splits.canMeet_single_pairs (hs : Splits H b F) (ha : InA H)
    (hc : PieceCaps F (remark H F b)) (he : Excess H b ≤ 1)
    (hm : UsesMarks H b D) (hp : PairList D) :
    CanMeet H D := by
  apply hs.meet_of_meet_joins
  exact hc.canMeet_single_pairs (hs.excess_le.trans he) (hm.add_joins hs)
    (hp.add_triples (fun e hj => ha.1.card3 e (Finset.mem_sdiff.mp hj).1))

theorem Splits.canMeet_free_pairs (hs : Splits H b F) (ha : InA H)
    (hc : PieceCaps F (remark H F b)) (he : Excess H b ≤ 2)
    (hm : UsesMarks H b D) (hp : PairList D) (hfree : FreePairs H D)
    (hlo : ∀ C ∈ comps F, LowOne C M)
    (hmargin : ∀ C ∈ comps F, C.card + 3 ≤ M) :
    CanMeet H D := by
  have ht := fun (e : Finset α) (hj : e ∈ H \ F) => ha.1.card3 e (Finset.mem_sdiff.mp hj).1
  apply hs.meet_of_meet_joins
  exact hc.canMeet_free_pairs (hs.excess_le.trans he) (hm.add_joins hs)
    (hp.add_triples ht) (hfree.add_triples hs.sub ht) hlo hmargin

theorem Splits.canMeet_zero (hs : Splits H b F) (ha : InA H)
    (hc : PieceCaps F (remark H F b)) (he : Excess H b ≤ 0)
    (hm : UsesMarks H b D) (hne : ∀ e ∈ D, e.Nonempty) :
    CanMeet H D := by
  apply hs.meet_of_meet_joins
  apply hc.canMeet_zero (hs.excess_le.trans he) (hm.add_joins hs)
  intro e hh
  rcases Finset.mem_union.mp hh with hd | hj
  · exact hne e hd
  · exact ha.edges_nonempty e (Finset.mem_sdiff.mp hj).1

/-- A prescription list encoded by the family of its singleton demands. -/
theorem canPrescribe_of_meet_singletons {X : Finset α}
    (hm : CanMeet H (X.image fun x => ({x} : Finset α))) : CanPrescribe H X := by
  obtain ⟨T,ht,hit⟩ := hm
  refine ⟨T,ht,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := hit {x} (Finset.mem_image_of_mem _ hx)
  obtain ⟨he,hT⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_singleton.mp he ▸ hT

theorem singleton_demands_marked {X : Finset α} (hv : X ⊆ verts H)
    (hb : ∀ x ∈ X, 0 < b x) :
    UsesMarks H b (X.image fun x => ({x} : Finset α)) where
  onVerts := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
    exact hv (Finset.mem_singleton.mp hxe ▸ hy)
  count x _ := by
    by_cases hx : x ∈ X
    · have hs : (X.image (fun y => ({y} : Finset α))).filter (x ∈ ·) ⊆ {{x}} := by
        intro e he
        obtain ⟨he,hxe⟩ := Finset.mem_filter.mp he
        obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he
        simp_all only [Finset.mem_singleton]
      exact (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]; exact hb x hx)
    · have hv : x ∉ verts (X.image (fun y => ({y} : Finset α))) := by
        intro h
        obtain ⟨e,he,hxe⟩ := Finset.mem_biUnion.mp h
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp he
        exact hx (Finset.mem_singleton.mp hxe ▸ hy)
      rw [deg_zero_of_not_mem hv]
      exact Nat.zero_le _

theorem Splits.noLeaf_zero (hs : Splits H b F) (ha : InA H)
    (hn : ∀ C ∈ comps F, 0 ≤ U C) (hlo : ∀ C ∈ comps F, LowOne C M)
    (he : Excess H b ≤ 0) (x : α) : deg H x ≠ 1 := by
  intro hx
  have hv : x ∈ verts F := by
    rw [hs.verts_eq]
    exact mem_verts_of_deg_pos (by omega)
  have hc : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hv,rfl⟩
  have h1 := one_le_deg (mem_verts_compOf hv)
  have h2 := PA757.deg_mono
    (Finset.Subset.trans (isClosedIn_of_mem_comps hc).1 hs.sub) x
  exact (hlo _ hc).noLeaf ((hs.piece_excess_le ha hn hc).trans he) x (by omega)

theorem Splits.prescribe_zero (hs : Splits H b F) (ha : Allowed H)
    (hn : ∀ C ∈ comps F, 0 ≤ U C) (hlo : ∀ C ∈ comps F, LowOne C M)
    (he : Excess H b ≤ 0) {X : Finset α} (hv : X ⊆ verts H)
    (hb : ∀ x ∈ X, 0 < b x) : CanPrescribe H X := by
  have hc : PieceCaps F (remark H F b) := by
    refine ⟨(ha.mono hs.sub).inA, hn, ?_, ?_⟩
    · intro C hC
      have h2 := (hs.sufficient.component hC).two_le_weight
      rwa [ncomp_of_mem_comps hC, weight_restrictMarks, mul_one] at h2
    · intro C hC
      apply (hlo C hC).prescribe_capacity ((ha.mono hs.sub).component hC).inA
      intro x hx
      have hu := (hs.piece_excess_le ha.inA hn hC).trans he
      exact prescribe_singleton_iff.mp (by simpa using (hlo C hC).pair hu hx hx)
  apply canPrescribe_of_meet_singletons
  apply hs.canMeet_zero ha.inA hc he (singleton_demands_marked hv hb)
  intro e hh
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hh
  exact Finset.singleton_nonempty _

end PA757
