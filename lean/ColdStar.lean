module

public import ColdLeaves
public import ColdDrop

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
After deleting the centre the three partners remain together, with excess at most two.
-/

@[expose] public section

open E757
namespace PA757
namespace ColdStar

variable {α : Type*} [DecidableEq α] {H F : System α} {b : α → ℕ}
  {x y z w p q r : α} {M L : ℕ} {e : Finset α}
  (s : ColdStar H F b M L w x p y q z r)
include s

theorem center : w ∈ verts H := deg_mem_iff.mp (by rw [s.star.deg_eq]; decide)

theorem strict : F ⊂ H := s.residual.symm ▸ del_strict s.center

theorem allowed : Allowed F := s.core.allowed.mono s.strict.1

theorem enough : Sufficient F (remark H F b) := s.core.enough.remark s.strict.1

theorem isolated : anchors H b ⊆ isolates H {w} := by
  obtain ⟨⟨hwx,_,hwy,_,hwz,_⟩,_⟩ := s.star.distinct s.core.allowed.inA.1
  intro t ht
  have dt := s.leaves t ht
  rw [s.old] at ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact leaf_isolated dt s.star.mem₁ (by simp) (by simp) hwx.symm
  · exact leaf_isolated dt s.star.mem₂ (by simp) (by simp) hwy.symm
  · exact leaf_isolated dt s.star.mem₃ (by simp) (by simp) hwz.symm

theorem no_old : weight F b = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_contra! hn
  have hmark := mem_anchors.mpr ⟨verts_mono s.strict.1 ht,Nat.pos_of_ne_zero hn⟩
  have hi := s.isolated hmark
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 (s.residual ▸ ht)

theorem survives : ({p,q,r} : Finset α) ∈ F := by
  obtain ⟨⟨_,hwp,_,hwq,_,hwr⟩,_⟩ := s.star.distinct s.core.allowed.inA.1
  rw [s.residual]
  exact Finset.mem_filter.mpr ⟨s.partner,by simp [hwp,hwq,hwr]⟩

theorem lost (he : e ∈ H \ F) :
    e = {w,x,p} ∨ e = {w,y,q} ∨ e = {w,z,r} := by
  rw [s.residual] at he
  exact s.star.eq_of_mem _ (Finset.mem_sdiff.mp he).1 (single_lost_mem he)

theorem lost_mem (he : e ∈ H) (hw : w ∈ e) : e ∈ H \ F := by
  rw [s.residual]
  exact Finset.mem_sdiff.mpr ⟨he,fun h =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hw (by simp)⟩

theorem partners : ({p,q,r} : Finset α) ⊆ anchors F (remark H F b) := by
  intro t ht
  have htF := mem_verts_of_mem s.survives ht
  refine mem_anchors.mpr ⟨htF,?_⟩
  rw [remark_apply htF]
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_left _ _)
  apply one_le_deg
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact mem_verts_of_mem (s.lost_mem s.star.mem₁ (by simp)) (by simp)
  · exact mem_verts_of_mem (s.lost_mem s.star.mem₂ (by simp)) (by simp)
  · exact mem_verts_of_mem (s.lost_mem s.star.mem₃ (by simp)) (by simp)

theorem link_subset (he : e ∈ linkDemands H F) : e ⊆ ({p,q,r} : Finset α) := by
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp he
  intro t ht
  obtain ⟨ht,hv⟩ := Finset.mem_inter.mp ht
  have htw : t ≠ w := fun h =>
    Finset.disjoint_left.mp (disjoint_verts_del H {w}) (s.residual ▸ hv) (by simp [h])
  have htold : t ∉ anchors H b := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (s.isolated h)).1).2 (s.residual ▸ hv)
  rw [s.old] at htold
  rcases s.lost hf with rfl|rfl|rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht htold ⊢ <;> tauto

theorem connected : Connected F := by
  have hp := mem_verts_of_mem s.survives (by simp : p ∈ ({p,q,r} : Finset α))
  let C := compOf F p
  have hC : C ∈ comps F := mem_comps.mpr ⟨p,hp,rfl⟩
  have hpart : ({p,q,r} : Finset α) ∈ C :=
    (isClosedIn_of_mem_comps hC).2 _ s.survives
      (Finset.not_disjoint_iff.mpr ⟨p,by simp,mem_verts_compOf hp⟩)
  apply connected_of_ncomp s.allowed.inA
  rw [ncomp_eq_card_comps]
  apply le_antisymm _ (Finset.card_pos.mpr ⟨C,hC⟩)
  rw [Finset.card_le_one]
  have hsub : comps F ⊆ {C} := by
    intro D hD
    obtain ⟨e,he,hD'⟩ := Finset.mem_biUnion.mp
      (connected_meeting_links s.core.conn s.strict hD)
    exact meeting_single_component hC (Finset.Subset.trans (s.link_subset he)
      (edge_subset_verts hpart)) hD'
  intro D hD E hE
  exact (Finset.mem_singleton.mp (hsub hD)).trans (Finset.mem_singleton.mp (hsub hE)).symm

theorem count : weight F (remark H F b) ≤ 3 := by
  have hw := weight_del_le s.core.allowed.inA (Finset.singleton_subset_iff.mpr s.center) 0
  have hzero : weight H 0 = 0 := by simp [weight]
  rw [hzero, Finset.sum_singleton, Pi.zero_apply, Nat.zero_add, single_loss_eq,
    s.star.deg_eq, ← s.residual,weight_remark] at hw
  have hi := s.core.many.trans (Finset.card_le_card s.isolated)
  rw [weight_remark,s.no_old]
  omega

theorem bound (he : Earlier α M) :
    Excess F (remark H F b) ≤ 2 ∧ tau H = tau F + 1 := by
  have hu := U_del s.core.allowed.inA s.core.conn (Finset.singleton_subset_iff.mpr s.center)
  rw [Finset.card_singleton, single_loss_eq, s.star.deg_eq, ← s.residual,
    s.connected.ncomp_eq_one s.allowed.inA] at hu
  have ht := (tau_del_bounds s.core.allowed.inA {w}).2
  rw [Finset.card_singleton,← s.residual] at ht
  have hm := s.core.size
  have hf := Finset.card_lt_card s.strict
  have he0 := he.excess_nonneg s.allowed s.enough (by omega)
  have hi := s.core.many.trans (Finset.card_le_card s.isolated)
  have hw := s.count
  have := s.core.upper
  rw [Excess_eq,s.connected.ncomp_eq_one s.allowed.inA] at he0 ⊢
  omega

theorem low : ∀ t ∈ anchors F (remark H F b), deg F t ≤ 2 := by
  intro t ht
  obtain ⟨ht,bt⟩ := mem_anchors.mp ht
  have hd := s.core.degs t (verts_mono s.strict.1 ht)
  rw [remark_apply ht] at bt
  have := deg_split s.strict.1 t
  omega

theorem incomp (he : Earlier α M) {a c t : α} (ht : t ∈ anchors H b)
    (hcover : ∀ e ∈ H \ F, a ∈ e ∨ c ∈ e ∨ t ∈ e) : Incomp F a c := by
  rintro T hT ⟨haT,hcT⟩
  have htr : IsTransversal H (insert t T) := by
    intro d hd
    by_cases h : d ∈ F
    · exact isTransversal_mono (Finset.subset_insert _ _) hT.1 d h
    rcases hcover d (Finset.mem_sdiff.mpr ⟨hd,h⟩) with ha|hc|ht'
    · exact ⟨a,Finset.mem_inter.mpr ⟨ha,Finset.mem_insert_of_mem haT⟩⟩
    · exact ⟨c,Finset.mem_inter.mpr ⟨hc,Finset.mem_insert_of_mem hcT⟩⟩
    exact ⟨t,Finset.mem_inter.mpr ⟨ht',Finset.mem_insert_self _ _⟩⟩
  have hle := Finset.card_insert_le t T
  have hge := tau_le_card htr
  have hsize := hT.2
  have hdrop := (s.bound he).2
  exact s.core.bad t ht ⟨insert t T,⟨htr,by omega⟩,Finset.mem_insert_self _ _⟩

theorem impossible (he : Earlier α M) (hl : Low α M L) (ht : SmallTools α M L) :
    False := by
  have hm := s.core.size
  have hn := s.core.order
  have hsize := Finset.card_lt_card s.strict
  obtain ⟨hpq,hpr,hqr⟩ := triple_ne s.core.allowed.inA.1 s.partner
  apply ht.no_triangle_two hl he s.allowed s.connected s.enough (by omega)
    (by omega) (s.bound he).1 s.low (s.partners (by simp)) (s.partners (by simp))
    (s.partners (by simp)) hpq hpr hqr
  · apply s.incomp he (show z ∈ anchors H b by rw [s.old]; simp)
    intro e he'
    rcases s.lost he' with rfl | rfl | rfl <;> simp
  · apply s.incomp he (show y ∈ anchors H b by rw [s.old]; simp)
    intro e he'
    rcases s.lost he' with rfl | rfl | rfl <;> simp
  apply s.incomp he (show x ∈ anchors H b by rw [s.old]; simp)
  intro e he'
  rcases s.lost he' with rfl | rfl | rfl <;> simp

end ColdStar
end PA757
