module

public import CrossAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Bookkeeping for a deletion that leaves two components and five terminals.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B : System α} {M L : ℕ}
  {x v y p q r s z : α} {e T W : Finset α}

namespace Cross

theorem star_fixed (ha : InA H) (h : ({v,x,y} : Finset α) ∈ H) (dv : deg H v = 3) :
    ∃ p r q s, Star3 H v x y p r q s := by
  obtain ⟨p,r,h₂,hn₂,_⟩ := exists_third_edge ha.1 dv h h (by simp) (by simp)
  obtain ⟨q,s,h₃,hn₃,hn₄⟩ := exists_third_edge ha.1 dv h h₂ (by simp) (by simp)
  exact ⟨p,r,q,s,star3_of_edges dv h h₂ h₃ hn₂.symm hn₃.symm hn₄.symm⟩

theorem mem_removed (he : e ∈ H) (hv : v ∈ e) : e ∈ H \ del H {v} :=
  Finset.mem_sdiff.mpr ⟨he,fun hh => Finset.disjoint_left.mp (Finset.mem_filter.mp hh).2
    hv (Finset.mem_singleton_self _)⟩

theorem removed_mem (he : e ∈ H \ del H {v}) : v ∈ e := by
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨he,Finset.disjoint_singleton_right.mpr h⟩)

theorem incident_deg (ha : InA H) (he : e ∈ H) (hv : v ∈ e) (hy : y ∈ e)
    (hn : v ≠ y) : deg H y = deg (del H {v}) y + 1 := by
  rw [deg_split (del_subset H {v})]
  congr 1
  apply Finset.card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  rw [Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro ⟨hf,hfy⟩
    exact eq_of_two_common ha.1 (Finset.mem_sdiff.mp hf).1 he hn (removed_mem hf) hfy hv hy
  · rintro rfl
    exact ⟨mem_removed he hv,hy⟩

theorem marked (ha : InA H) (hs : Star3 H v x y p r q s)
    (dx : deg H x = 1) (t : α) (ht : t ∈ verts (del H {v})) :
    0 < remark H (del H {v}) 0 t ↔ t = y ∨ t = p ∨ t = r ∨ t = q ∨ t = s := by
  have xv : x ≠ v := (triple_ne ha.1 hs.mem₁).1.symm
  have hi := leaf_isolated dx hs.mem₁ (by simp) (by simp) xv
  have ntx : t ≠ x := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 (h ▸ ht)
  have ntv : t ≠ v := fun h => Finset.disjoint_left.mp (disjoint_verts_del H {v}) ht
    (Finset.mem_singleton.mpr h)
  rw [remark_apply ht, Pi.zero_apply, Nat.zero_add, deg_mem_iff]
  constructor
  · intro h
    obtain ⟨f,hf,htf⟩ := in_verts_iff.mp h
    rcases hs.eq_of_mem f (Finset.mem_sdiff.mp hf).1 (removed_mem hf) with rfl|rfl|rfl <;>
      simp only [Finset.mem_insert,Finset.mem_singleton] at htf <;> tauto
  rintro (rfl|rfl|rfl|rfl|rfl)
  · exact mem_verts_of_mem (mem_removed hs.mem₁ (v := v) (by simp)) (by simp)
  · exact mem_verts_of_mem (mem_removed hs.mem₂ (v := v) (by simp)) (by simp)
  · exact mem_verts_of_mem (mem_removed hs.mem₂ (v := v) (by simp)) (by simp)
  · exact mem_verts_of_mem (mem_removed hs.mem₃ (v := v) (by simp)) (by simp)
  · exact mem_verts_of_mem (mem_removed hs.mem₃ (v := v) (by simp)) (by simp)

theorem comp_glue (ha : InA F) (hc : comps F = {A,B}) (hne : A ≠ B)
    (ht : IsTauSet A T) (hw : IsTauSet B W) : IsTauSet F (T ∪ W) := by
  have hh := del_eq_union ha.edges_nonempty hc
  have hA : A ∈ comps F := by rw [hc]; simp
  have hB : B ∈ comps F := by rw [hc]; simp
  have hd := disjoint_verts_of_comps hA hB hne
  have haA := ha.mono (isClosedIn_of_mem_comps hA).1
  have haB := ha.mono (isClosedIn_of_mem_comps hB).1
  rw [hh]
  have Hcov := transversal_union ht.1 hw.1
  refine ⟨Hcov,le_antisymm ?_ (tau_le_card Hcov)⟩
  rw [tau_union_of_disjoint haA.edges_nonempty haB.edges_nonempty hd]
  exact (Finset.card_union_le _ _).trans (by rw [ht.2,hw.2])

theorem blocks (hs : Star3 H v x y p r q s) (ha : InA H) (hav : Available H v)
    (ht : IsTauSet (del H {v}) T)
    (hy : y ∈ T) (hp : p ∈ T ∨ r ∈ T) (hq : q ∈ T ∨ s ∈ T) : False := by
  have hit : IsTransversal H T := by
    intro f hf
    by_cases hv : v ∈ f
    · rcases hs.eq_of_mem _ hf hv with rfl|rfl|rfl
      · exact ⟨y,Finset.mem_inter.mpr ⟨by simp,hy⟩⟩
      · rcases hp with hp|hr
        · exact ⟨p,Finset.mem_inter.mpr ⟨by simp,hp⟩⟩
        · exact ⟨r,Finset.mem_inter.mpr ⟨by simp,hr⟩⟩
      · rcases hq with hq|hs
        · exact ⟨q,Finset.mem_inter.mpr ⟨by simp,hq⟩⟩
        · exact ⟨s,Finset.mem_inter.mpr ⟨by simp,hs⟩⟩
    exact ht.1 _ (Finset.mem_filter.mpr ⟨hf, Finset.disjoint_singleton_right.mpr hv⟩)
  have h1 := (tau_le_card hit).trans ht.2.le
  have h2 := (available_iff ha).mp hav
  omega

theorem deg_at_mark (ha : Allowed H) (hf : F ⊆ H) (hc : A ∈ comps F)
    (hz : z ∈ verts A) (hm : 0 < remark H F 0 z) : deg A z ≤ 2 := by
  have hzF := verts_mono (isClosedIn_of_mem_comps hc).1 hz
  rw [remark_apply hzF,Pi.zero_apply,Nat.zero_add] at hm
  have h := deg_split hf z
  have h' := ha.subcubic z
  rw [component_deg hc hz]
  omega

theorem mark_at (hc : A ∈ comps (del H {v})) (hz : z ∈ verts A)
    (he : e ∈ H) (hv : v ∈ e) (hze : z ∈ e) :
    0 < remark H (del H {v}) 0 z := by
  have hzF := verts_mono (isClosedIn_of_mem_comps hc).1 hz
  rw [remark_apply hzF,Pi.zero_apply,Nat.zero_add]
  exact one_le_deg (mem_verts_of_mem (mem_removed he hv) hze)

theorem links [Infinite α] (he : Earlier α M) (hl : Low α M L)
    (ha : Allowed H) (hf : F ⊆ H) (hc : A ∈ comps F)
    (hs : Sufficient F (remark H F 0)) (hm : F.card + 2 ≤ M) (hn : F.card + 2 < L)
    (hu : Excess F (remark H F 0) ≤ 4)
    (hz : z ∈ verts A) (hp : p ∈ verts A) (hr : r ∈ verts A)
    (mz : 0 < remark H F 0 z) (mp : 0 < remark H F 0 p) (mr : 0 < remark H F 0 r)
    (he' : ({v,p,r} : Finset α) ∈ H \ F) :
    ∃ T, IsTauSet A T ∧ z ∈ T ∧ (p ∈ T ∨ r ∈ T) := by
  have hmA := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
  have huA := (he.component_budget (ha.mono hf) hs (by omega) hc).trans hu
  have hrp := (triple_ne ha.inA.1 (Finset.mem_sdiff.mp he').1).2.2
  have hadj : ¬ (adjGraph A).Adj p r := by
    intro h
    obtain ⟨_,f,hf',hpf,hrf⟩ := adj_iff_incident.mp h
    have hF := (isClosedIn_of_mem_comps hc).1 hf'
    have hh := eq_of_two_common ha.inA.1 (Finset.mem_sdiff.mp he').1
      (hf hF) hrp (by simp) (by simp) hpf hrf
    exact (Finset.mem_sdiff.mp he').2 (hh.symm ▸ hF)
  have hcan := hl.marked_prescribe_pair he ((ha.mono hf).component hc)
    (connected_component (ha.inA.mono hf) hc) (hs.component hc)
    (by rw [excess_restrict]; exact huA) (by omega) (by omega)
    hz hp hr (by rwa [restrictMarks_apply hz]) (by rwa [restrictMarks_apply hp])
    (by rwa [restrictMarks_apply hr]) (deg_at_mark ha hf hc hz mz) (deg_at_mark ha hf hc hp mp)
    (deg_at_mark ha hf hc hr mr)
    (he.components_available (ha.mono hf) hs (by omega) (by omega) _ hc _ hz)
    hrp hadj
  obtain ⟨T,ht,hcov⟩ := hcan
  obtain ⟨a,ha'⟩ := hcov {z} (by simp)
  obtain ⟨hza,hat⟩ := Finset.mem_inter.mp ha'
  obtain rfl := Finset.mem_singleton.mp hza
  obtain ⟨b,hb⟩ := hcov {p,r} (by simp)
  obtain ⟨hpb,hbt⟩ := Finset.mem_inter.mp hb
  refine ⟨T,ht,hat,?_⟩
  rcases Finset.mem_insert.mp hpb with h|h
  · exact Or.inl (h ▸ hbt)
  exact Or.inr ((Finset.mem_singleton.mp h) ▸ hbt)

end Cross
end PA757
