module

public import CrossOrder
public import LinkLift

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
The crossing of the two free links at a cubic corner of a leaf.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B : System α} {M L : ℕ}
  {x v y : α} {e : Finset α}

theorem Earlier.crossed [Infinite α] (he : Earlier α M) (hl : Low α M L)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card + 2 ≤ M) (hn : H.card < L)
    (hu : U H ≤ 3) (he' : e ∈ H) (hx : x ∈ e) (hv : v ∈ e) (hy : y ∈ e)
    (hxy : x ≠ y) (hvy : v ≠ y) (dx : deg H x = 1) (dv : deg H v = 3) :
    ∃ A B p q r s, CrossCase H x v y A B p q r s := by
  have hvH := mem_verts_of_mem he' hv
  have hxv : x ≠ v := by intro hh; rw [hh] at dx; omega
  obtain ⟨z,hvz,hxz,hez⟩ := exists_third ha.inA.1 he' hv hx hxv.symm
  have hyz : y = z := by
    rw [hez] at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    tauto
  subst z
  subst e
  obtain ⟨p,r,q,s,hs⟩ := Cross.star_fixed ha.inA he' dv
  have hix := leaf_isolated dx he' hx hv hxv
  have hpos := Finset.card_pos.mpr (show (isolates H {v}).Nonempty from ⟨x,hix⟩)
  obtain ⟨h0,h1,h2⟩ := he.one_del ha hc (by omega) hvH
  have hav := he.available_of_U ha hc (by omega) (by omega) hvH
  have hdeg := card_eq_card_del_add_deg H v
  have hK : ncomp (del H {v}) = 2 := by
    by_contra hn2
    apply hl.links_obstruction he ha hc (by omega) (by omega) hav (Finset.Subset.refl _)
    · rw [single_loss_eq,dv]
    · rw [removed_count (Finset.singleton_subset_iff.mpr hvH),Finset.card_singleton]; omega
    · omega
  have hI : isolates H {v} = {x} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hix)
    rw [Finset.card_singleton]; omega
  have hsurv : ∀ t, t ∈ verts H → t ≠ v → t ≠ x → t ∈ verts (del H {v}) := by
    intro t ht tv tx
    by_contra nt
    have hi : t ∈ isolates H {v} := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨ht,nt⟩,by simp [tv]⟩
    rw [hI] at hi
    exact tx (Finset.mem_singleton.mp hi)
  have hyF := hsurv y (mem_verts_of_mem he' hy) hvy.symm hxy.symm
  let A := compOf (del H {v}) y
  have hA : A ∈ comps (del H {v}) := mem_comps.mpr ⟨y,hyF,rfl⟩
  have hyA : y ∈ verts A := mem_verts_compOf hyF
  have huF : Excess (del H {v}) (remark H (del H {v}) 0) ≤ 4 := by omega
  rw [ncomp_eq_card_comps] at hK
  obtain ⟨B,hB,hne,hEq⟩ := card_two_other hK hA
  have hmarks := hc.remark (del_strict hvH)
  have hElse : ∃ t ∈ verts B, 0 < remark H (del H {v}) 0 t := by
    have hw := (hmarks.component hB).two_le_weight
    rw [ncomp_of_mem_comps hB,weight_restrict] at hw
    by_contra! hk
    have hz : weight B (remark H (del H {v}) 0) = 0 :=
      Finset.sum_eq_zero fun t ht => Nat.eq_zero_of_le_zero (hk t ht)
    omega
  have hh : Cross.Dual H x v y A B := by
    refine ⟨ha.inA,hav,dx,dv,hne.symm,hEq,hA,hB,hyA,hElse,
      he.components_available (ha.mono (del_subset _ _)) hmarks (by omega) (by omega),?_,?_⟩
    · intro C z a b hc hz haC hbC mz edge
      exact Cross.links he hl ha (del_subset H {v}) hc hmarks (by omega) (by omega) huF hz haC hbC mz
        (Cross.mark_at hc haC edge (by simp) (by simp)) (Cross.mark_at hc hbC edge (by simp) (by simp))
        (Cross.mem_removed edge (by simp))
    · intro t ht tv tx
      have h := hsurv t ht tv tx
      rw [del_eq_union (ha.inA.mono (del_subset _ _)).edges_nonempty hEq,verts_union] at h
      exact Finset.mem_union.mp h
  obtain ⟨p',q',r',s',hr⟩ := hh.extract hs
  exact ⟨A,B,p',q',r',s',hr⟩

end PA757
