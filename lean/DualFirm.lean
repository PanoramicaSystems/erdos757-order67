import AtomCost
/- The two regular components realize the Cross.Dual interface of CrossOrder.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

theorem Firm.take (h : Firm C) (al : Allowed K) (hc : C ∈ comps (del K {a}))
    (hz : z ∈ verts C) (hp : p ∈ verts C) (hq : q ∈ verts C)
    (mz : 0 < remark K (del K {a}) 0 z) (he : ({a,p,q}:link) ∈ K) :
    ∃ T, IsTauSet C T ∧ z ∈ T ∧ (p ∈ T ∨ q ∈ T) := by
  by_contra nt
  have ip : Incomp C z p := fun T ht x => nt ⟨T,ht,x.1,.inl x.2⟩
  have iq : Incomp C z q := fun T ht x => nt ⟨T,ht,x.1,.inr x.2⟩
  have dz := Cross.deg_at_mark al (del_subset K {a}) hc hz mz
  have dp := Cross.deg_at_mark al (del_subset K {a}) hc hp
    (Cross.mark_at hc hp he (by simp) (by simp))
  have dq := Cross.deg_at_mark al (del_subset K {a}) hc hq
    (Cross.mark_at hc hq he (by simp) (by simp))
  have pq := (triple_ne al.inA.1 he).2.2
  have edge := (h.partners hz hp hq dz dp dq pq ip iq).2
  have hd := (isClosedIn_of_mem_comps hc).1 edge
  have eq := eq_of_two_common al.inA.1 he (del_subset K {a} hd) pq
    (by simp) (by simp) (by simp) (by simp)
  exact (Finset.mem_sdiff.mp (Cross.mem_removed he (show a ∈ _ by simp))).2 (eq ▸ hd)

theorem Tip.dual (h : Tip H K R M v a b) (ab : Sides R A B) (ba : b ∈ verts A)
    (la : Firm A) (lb : Firm B) : ∃ p q r s, CrossCase K v a b A B p q r s := by
  have eq := h.eq
  subst R
  have cf : ∀ C ∈ comps (del K {a}), Firm C := by
    intro C hc
    rw [ab.pair] at hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact la
    rw [Finset.mem_singleton.mp hc]
    exact lb
  have sp := h.cf.remark (del_strict h.ha)
  obtain ⟨x,hx,_⟩ := component_two_anchors sp ab.hb
  have d : Cross.Dual K v a b A B := by
    refine ⟨h.allowed.inA,h.av _ h.ha,h.dv,h.da,ab.ne,ab.pair,ab.ha,ab.hb,ba,
      ⟨x,mem_anchors.mp hx⟩,fun _ hc => (cf _ hc).avail,?_,?_⟩
    · intro C z p q hc
      exact (cf _ hc).take h.allowed hc
    intro x hx xa xv
    exact ab.either (h.live hx xa xv)
  obtain ⟨_,_,_,_,star⟩ := Cross.star_fixed h.allowed.inA h.edge h.da
  exact d.extract star

theorem Facing.paired (h : Facing H M v a b c d) (la : Firm A) (lb : Firm B)
    (n : A.card ≠ 1 ∨ B.card ≠ 1) (w : CrossCase (del H {c}) v a b A B p q r s) :
    Paired H v a b c A B p q r s := by
  have k := h.tip
  have star := star3_of_edges h.da (k.sub w.star.mem₁) (k.sub w.star.mem₂) (k.sub w.star.mem₃)
    w.star.ne₁₂ w.star.ne₁₃ w.star.ne₂₃
  have sub := del_subset (del H {c}) {a}
  have db := Cross.deg_at_mark k.allowed sub w.left w.yA ((w.marksA _ w.yA).mpr (.inl rfl))
  have dp := Cross.deg_at_mark k.allowed sub w.left w.pA ((w.marksA _ w.pA).mpr (.inr (.inl rfl)))
  have dq := Cross.deg_at_mark k.allowed sub w.left w.qA ((w.marksA _ w.qA).mpr (.inr (.inr rfl)))
  have dr := Cross.deg_at_mark k.allowed sub w.right w.rB ((w.marksB _ w.rB).mpr (.inl rfl))
  have ds := Cross.deg_at_mark k.allowed sub w.right w.sB ((w.marksB _ w.sB).mpr (.inr rfl))
  obtain ⟨_,_,_,⟨_,pq,_⟩,_⟩ := star.distinct h.h.a.inA.1
  obtain ⟨leaf,edge⟩ := la.partners w.yA w.pA w.qA db dp dq pq w.ip w.iq
  exact ⟨h.h.a,h.da,h.noac,star,w.ne,by rw [k.eq];exact w.components,k.tr.cover.symm,la,lb,
    n,edge,leaf,dp,dq,dr,ds,w.rB,w.sB,w.irs⟩

theorem Facing.wing (h : Facing H M v a b c d) (nt : ¬ Connected (del H {a,c})) :
    ∃ A B p q r s, Paired H v a b c A B p q r s := by
  obtain ⟨A,B,_,_,_,k,sp,eq⟩ := h.tip.crosses nt
  obtain ⟨la,lb,n⟩ := h.firms k sp eq
  obtain ⟨_,ba,vb⟩ := triple_ne h.tip.allowed.inA.1 h.tip.edge
  have bh := h.tip.live (mem_verts_of_mem h.tip.edge (show b ∈ _ by simp)) ba.symm vb.symm
  rcases k.sides.either bh with y|y
  · obtain ⟨_,_,_,_,w⟩ := h.tip.dual k.sides y la lb
    exact ⟨_,_,_,_,_,_,h.paired la lb n w⟩
  obtain ⟨_,_,_,_,w⟩ := h.tip.dual k.sides.rev y lb la
  exact ⟨_,_,_,_,_,_,h.paired lb la n.symm w⟩

/-- Matching the two orientations follows the end of Opposite.lean. -/
theorem Facing.conn (h : Facing H M v a b c d) : Connected (del H {a,c}) := by
  by_contra nt
  obtain ⟨A,B,p,q,r,s,u⟩ := h.wing nt
  obtain ⟨C,D,i,j,x,y,w⟩ := h.swap.wing (by rw [Finset.pair_comm];exact nt)
  have l := w.aSide
  have hr : D ∈ comps (del H {c,a}) := by rw [w.components];simp
  have ne := w.ne
  rw [Finset.pair_comm c a,u.components] at l hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at l hr
  rcases l with rfl|rfl <;> rcases hr with rfl|rfl
  · exact ne rfl
  · exact u.all_same w
  · exact u.excludes_other w
  exact ne rfl

theorem Facing.good (h : Facing H M v a b c d) :
    OppositeStep H (del H {a,c}) ∧ (∀ x, deg (del H {a,c}) x ≠ 1) := by
  obtain ⟨_,_,_,w,_⟩ := h.tip.req
  exact h.tip.tr.good w h.tip.price h.conn

#print axioms Facing.good
end PA757.Review.Psi
