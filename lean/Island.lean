import JoinPair
/- The two components when there is no join, and their three incompatible contacts.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w : ℝ}

structure Island (H A : sys) (M : ℕ) (u v w : ℝ) : Prop where
  base : Challenge H M
  sub : A ⊂ H
  small : A.card + 4 ≤ M
  edge : border H A = {u,v,w}
  cheap : val A ≤ 145
  uv : Incomp A u v
  uw : Incomp A u w
  vw : Incomp A v w

namespace Island
variable (r : Island H A M u v w)
include r

theorem front : Island H A M v u w :=
  ⟨r.base,r.sub,r.small,r.edge.trans (Finset.insert_comm _ _ _),r.cheap,r.uv.symm,r.vw,r.uw⟩
theorem back : Island H A M u w v :=
  ⟨r.base,r.sub,r.small,by rw [r.edge,Finset.pair_comm v],r.cheap,r.uw,r.uv,r.vw.symm⟩
theorem first : u ∈ border H A := by rw [r.edge];simp
theorem hu : u ∈ verts A := (Finset.mem_inter.mp r.first).1
theorem hv : v ∈ verts A := r.front.hu
theorem hw : w ∈ verts A := r.back.front.hu
theorem na : A.Nonempty := by obtain ⟨e,he,_⟩ := in_verts_iff.mp r.hu;exact ⟨_,he⟩
theorem side : Border H A (H \ A) (border H A) M :=
  ⟨r.base,r.na,Finset.sdiff_nonempty.mpr r.sub.2,Finset.disjoint_sdiff,
    by rw [Finset.union_comm,Finset.sdiff_union_of_subset r.sub.1],rfl⟩
theorem a : Allowed A := r.side.a
theorem card : (border H A).card = 3 :=
  le_antisymm (by rw [r.edge]; exact Finset.card_le_three) (r.base.width r.sub r.na)
theorem c : CutFree A := r.base.free_three r.sub r.na r.card.le
theorem min : 52 ≤ val A := r.base.border52 r.sub r.na r.card.le
theorem ne : u ≠ v ∧ u ≠ w ∧ v ≠ w := ne_of_three (r.edge ▸ r.card)
theorem du : deg A u ≤ 2 := r.side.low r.first
theorem dv : deg A v ≤ 2 := r.front.du
theorem dw : deg A w ≤ 2 := r.back.front.du
theorem av : AllAvail A := r.base.prior.all_free r.a r.c r.side.lt.le (by have := r.cheap;omega)
theorem leaf (dx : deg A x = 1) : x ∈ ({u,v,w}:link) := r.edge ▸ r.side.leaf_contact dx
theorem single (h : A.card = 1) : ({u,v,w}:link) ∈ A := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  have em : e ∈ A := he ▸ Finset.mem_singleton_self _
  have sub : border H A ⊆ e := by
    have hh : border H A ⊆ verts A := Finset.inter_subset_left
    rwa [show verts A = e by rw [he,verts_singleton]] at hh
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [r.a.inA.1.card3 _ em,r.card])
  rw [← r.edge,eq]
  exact em

end Island

namespace TwoView
variable (r : TwoView H K F D A B M x b)
include r

theorem equal : F = K := Finset.Subset.antisymm r.sp.sub
  (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp r.no_join))

theorem three : D.card = 3 := by rw [r.num,r.no_join]
theorem see (he : e ∈ D) : A ∈ meetingPieces F e := by
  have eq := Finset.eq_of_subset_of_card_le (seen_sub (F:=F) (C:=A) (D:=D))
    (r.three.trans_le r.tend)
  exact (seen_iff.mp (show e ∈ seen F D A by rw [eq];exact he)).2

theorem crossing (he : e ∈ D) : Spans A B e := by
  obtain ⟨p,hp,pa⟩ := met_point (r.see he)
  obtain ⟨q,hq,qb⟩ := met_point (r.swap.see he)
  have ne : p ≠ q := fun h => Finset.disjoint_left.mp r.s.dis pa (h.symm ▸ qb)
  have hh : e.card = 2 := by
    apply r.pair
    rw [r.demands,r.equal] at he
    simpa using he
  exact ⟨_,pa,_,qb,(Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩)
    (by rw [Finset.card_pair ne,hh])).symm⟩

theorem ip (he : e ∈ D) (hf : f ∈ D) (ne : e ≠ f) (up : u ∈ e) (vq : v ∈ f) :
    Incomp A u v := by
  by_contra no
  exact r.block he hf ne (fun _ h _ _ => r.swap.see h)
    (by have := (cap_range b B).1;rw [r.three];omega) (pair_meet up vq no)

theorem ceiling : val A ≤ 145 := by
  have := r.s.w b
  have := r.weight_eq
  have := r.no_join
  have := r.c3 r.s.ha
  have := r.c52 r.s.hb (by omega)
  have := r.bill
  have := r.base.v
  omega

theorem obtain_island (o : PortOrder D e f g) (ue : u ∈ e) (vf : v ∈ f) (wg : w ∈ g)
    (ua : u ∈ verts A) (va : v ∈ verts A) (wa : w ∈ verts A) :
    Island H A M u v w := by
  have uv := r.ip o.he o.hf o.ef ue vf
  have uw := r.ip o.he o.hg o.eg ue wg
  have vw := r.ip o.hf o.hg o.fg vf wg
  have mem : ∀ {i : link} {y : ℝ}, i ∈ D → y ∈ i → y ∈ verts A → y ∈ border H A := by
    intro i y hi yi ya
    have left : i ∈ linkDemands H K := by rw [r.demands,r.equal] at hi;simpa using hi
    have h : insert x i ∈ H \ A := Finset.mem_sdiff.mpr ⟨r.restore left,fun ha =>
      r.nox (verts_mono r.s.sub (mem_verts_of_mem ha (Finset.mem_insert_self _ _)))⟩
    exact Finset.mem_inter.mpr ⟨ya,mem_verts_of_mem h (Finset.mem_insert_of_mem yi)⟩
  have sub : ({u,v,w}:link) ⊆ border H A := Finset.insert_subset_iff.mpr
    ⟨mem o.he ue ua,Finset.insert_subset_iff.mpr
      ⟨mem o.hf vf va,Finset.singleton_subset_iff.mpr (mem o.hg wg wa)⟩⟩
  refine ⟨r.base,r.strict_piece r.s.ha,r.margin,(Finset.eq_of_subset_of_card_le sub ?_).symm,
    r.ceiling,uv,uw,vw⟩
  have := (r.mi.piece r.s.ha).bound
  have := r.s.w b
  have := r.weight_eq
  have := r.no_join
  have := r.c3 r.s.hb
  have nuv := (r.av _ ua).ne_of_incomp uv
  have nuw := (r.av _ ua).ne_of_incomp uw
  have nvw := (r.av _ va).ne_of_incomp vw
  rw [Finset.card_insert_of_notMem (show u ∉ ({v,w}:link) by simp [nuv,nuw]),Finset.card_pair nvw]
  omega

end TwoView
#print axioms TwoView.obtain_island
end PA757.Review.Psi
