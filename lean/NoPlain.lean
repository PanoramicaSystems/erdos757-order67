import FirmLeaf
/- Adapted from FourTerminal and FourNo222. All demands are served by complementary corners.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

open PA757.Cycles

namespace PlainCase
variable (h : PlainCase H R L D B x u v w i a j b p q M) {S : link}
include h

theorem leafD : FirmLeaf D q i j :=
  ⟨h.left,t31 h.pieces.inD,h.pieces.q_leaf,
    h.pieces.low_for h.pieces.hd (by simp),h.pieces.low_for h.pieces.hd (by simp)⟩

theorem leafB : FirmLeaf B p a b := by
  obtain ⟨ia,_,ib,aj,ab,jb⟩ := h.source.distinct h.arm
  have z : MovedFour H (del H {x}) R L u v w i a j b p q M :=
    ⟨h.arm,h.source.four h.arm,h.pieces.toChange⟩
  have aB := z.leftout h.pieces h.left (by simp) ia.symm aj
  have bB := z.leftout h.pieces h.left (by simp) ib.symm jb.symm
  have dp := h.pieces.low_for h.pieces.hb (Finset.mem_insert_self _ _)
  have da := h.pieces.low_for h.pieces.hb (show a ∈ _ by simp)
  have db := h.pieces.low_for h.pieces.hb (show b ∈ _ by simp)
  have := h.arm.count
  have := h.source.min.m
  have := z.cap
  have ip : ∀ {z}, z ∈ ({i,a,j,b}:link) → Incomp B p z := h.pieces.no_both_b h.source.min.prior (by omega) (by omega)
  obtain ⟨leaf,edge⟩ := h.right.partners h.pieces.inp aB bB dp da db ab
    (ip (by simp)) (ip (by simp))
  exact ⟨h.right,edge,leaf,da,db⟩

theorem survives (ht : (adjGraph H).Adj x t) (htu : t ≠ u) : t ∈ verts R := by
  have hx := h.source
  have hd := neighbor_loss hx.min.a.inA.1 ht
  have tv : t ≠ v := by
    intro eq
    rw [eq,hx.dv,hx.dv'] at hd
    omega
  have tw : t ≠ w := by
    intro eq
    rw [eq,hx.dw,hx.dw'] at hd
    omega
  obtain ⟨xt,e,he,_,hte⟩ := adj_iff_incident.mp ht
  have hm : t ∈ verts (del H {x}) := by
    rw [hx.min.after_one]
    exact Finset.mem_erase.mpr ⟨xt.symm,mem_verts_of_mem he hte⟩
  by_contra hn
  have hgone := Finset.mem_sdiff.mpr ⟨hm,hn⟩
  rw [h.arm.gone] at hgone
  simp [htu,tv,tw] at hgone

theorem inherited (ht : t ∈ verts R) : deg L t ≤ deg R t := by
  have tq : t ≠ q := fun eq => h.pieces.fresh (eq ▸ ht)
  rw [h.pieces.eq,deg_insert_fresh h.pieces.new]
  split
  next hm =>
    have hm' : t ∈ ({i,j,p} : link) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
      tauto
    exact (deg_erase_add_one h.pieces.old hm').le
  next => exact (Nat.add_zero _).trans_le (deg_mono (Finset.erase_subset _ _) _)


theorem terminal (ht : (adjGraph H).Adj x t) (htu : t ≠ u) (htp : t ≠ p) :
    Terminal D q i j t ∨ Terminal B p a b t := by
  have hr := h.survives ht htu
  have tq : t ≠ q := fun eq => h.pieces.fresh (eq ▸ hr)
  have htL := h.pieces.kept hr
  have h₁ := h.source.min.a.subcubic t
  have h₂ := neighbor_loss h.source.min.a.inA.1 ht
  have h₃ := deg_split h.arm.cut.sub.1 t
  have h₄ := h.inherited hr
  have limit : t ∈ ({i,a,j,b} : link) → deg L t ≤ 1 := by
    intro hm
    rw [←h.arm.ends] at hm
    have hmark := (mem_anchors.mp hm).2
    rw [remark_apply hr,Pi.zero_apply,zero_add] at hmark
    omega
  rw [←h.pieces.split,verts_union] at htL
  rcases Finset.mem_union.mp htL with hd|hb
  · refine .inl ⟨hd,tq,by rw [component_deg h.pieces.hd hd]; omega,?_⟩
    intro hc
    rw [component_deg h.pieces.hd hd]
    exact limit (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  · refine .inr ⟨hb,htp,by rw [component_deg h.pieces.hb hb]; omega,?_⟩
    intro hc
    rw [component_deg h.pieces.hb hb]
    exact limit (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)

theorem old_pair (hc : C ∈ comps L) (hy : y ∈ verts R) (hz : z ∈ verts R)
    (ha : (adjGraph C).Adj y z) : (adjGraph R).Adj y z := by
  obtain ⟨yz,e,he,hye,hze⟩ := adj_iff_incident.mp ha
  have heL := (isClosedIn_of_mem_comps hc).1 he
  by_cases eq : e = {i,j,q}
  · have hsub : ∀ t ∈ verts R, t ∈ e → t ∈ ({i,j,p} : link) := by
      intro t ht hte
      have hne : t ≠ q := fun htq => h.pieces.fresh (htq ▸ ht)
      simp only [eq,Finset.mem_insert,Finset.mem_singleton] at hte ⊢
      tauto
    exact inc h.pieces.old (hsub _ hy hye) (hsub _ hz hze) yz
  exact inc (Finset.mem_of_mem_erase (h.pieces.fromR heL eq)) hye hze yz

theorem pair_nonadj (hc : C ∈ comps L) (hy : y ∈ verts R) (hz : z ∈ verts R)
    (he : ({x,y,z} : link) ∈ H) : ¬ (adjGraph C).Adj y z := by
  intro ha
  obtain ⟨yz,f,hf,hyf,hzf⟩ := adj_iff_incident.mp (h.old_pair hc hy hz ha)
  have hf' := h.arm.cut.sub.1 hf
  have eq := eq_of_two_common h.source.min.a.inA.1 he (del_subset _ _ hf')
    yz (by simp) (by simp) hyf hzf
  exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hf').2
    (show x ∈ f by rw [←eq]; simp)


theorem choose : ∃ f t y z, PA757.Four.Layout.Pick H x u p f t y z := by
  have hl := h.source.min.a.inA.1
  obtain ⟨xu,e,he,hxe,hue⟩ := adj_iff_incident.mp h.source.adj
  obtain ⟨c,d,hf,fe,_⟩ := exists_third_edge hl h.source.dx he he hxe hxe
  obtain ⟨r,s,hg,ge,gf⟩ := exists_third_edge hl h.source.dx he hf hxe (by simp)
  have avoids : ∀ {e'}, e' ∈ H → e' ≠ e → x ∈ e' → u ∉ e' :=
    fun {_} he' hn hx hu => hn (eq_of_two_common hl he' he xu hx hu hxe hue)
  have use_pair : ∀ {f y z}, f ∈ H → f ≠ e → x ∈ f →
      ({x,y,z} : link) ∈ H → ({x,y,z} : link) ≠ e →
      f ≠ {x,y,z} → p ∉ ({x,y,z} : link) → ∃ t, PA757.Four.Layout.Pick H x u p f t y z := by
    intro f y z hF nF hx hG nG fg hp
    have hn : ¬ f ⊆ ({x,p} : link) := by
      intro hs
      have hcount := Finset.card_le_card hs
      rw [hl.card3 _ hF] at hcount
      have := Finset.card_insert_le x ({p} : link)
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht'
    exact ⟨t,hF,hx,ht,avoids hF nF hx,Ne.symm ht'.1,ht'.2,hG,
      avoids hG nG (by simp),hp,fg⟩
  by_cases hp : p ∈ ({x,c,d} : link)
  · have hx : x ≠ p := by
      have hk := verts_mono h.arm.cut.sub.1 h.pieces.inR
      rw [h.source.min.after_one] at hk
      exact (Finset.mem_erase.mp hk).1.symm
    have hn : p ∉ ({x,r,s} : link) :=
      fun hpg => gf (eq_of_two_common hl hg hf hx (by simp) hpg (by simp) hp)
    obtain ⟨t,ht⟩ := use_pair hf fe (by simp) hg ge gf.symm hn
    exact ⟨_,_,_,_,ht⟩
  obtain ⟨t,ht⟩ := use_pair hg ge (by simp) hf fe gf hp
  exact ⟨_,_,_,_,ht⟩


theorem serve {f : link} (k : PA757.Four.Layout.Pick H x u p f t y z) :
    Selection D B i j a b t y ∨ Selection D B i j a b t z := by
  obtain ⟨xy,xz,yz⟩ := triple_ne h.source.min.a.inA.1 k.second
  have yt := inc k.second (by simp) (by simp) xy
  have zt := inc k.second (by simp) (by simp) xz
  have yu : y ≠ u := fun eq => k.miss_u (by simp [eq])
  have zu : z ≠ u := fun eq => k.miss_u (by simp [eq])
  have yp : y ≠ p := fun eq => k.miss_p (by simp [eq])
  have zp : z ≠ p := fun eq => k.miss_p (by simp [eq])
  have ty := h.survives yt yu
  have tz := h.survives zt zu
  have ht := inc k.first k.incident k.terminal k.xt
  have tu : t ≠ u := fun eq => k.miss (eq ▸ k.terminal)
  exact h.leafD.serve h.leafB h.many (h.terminal ht tu k.tp)
    (h.terminal yt yu yp) (h.terminal zt zu zp) yz
    (h.pair_nonadj h.pieces.hd ty tz k.second) (h.pair_nonadj h.pieces.hb ty tz k.second)

theorem restore (hs : IsTransversal L S)
    (hv : (i ∈ S ∧ b ∈ S) ∨ (j ∈ S ∧ a ∈ S)) :
    IsTransversal (del H {x}) (insert u S) := by
  have hr : IsTransversal R S := by
    intro e he
    by_cases eq : e = {i,j,p}
    · rcases hv with ⟨hi,_⟩|⟨hj,_⟩
      · exact ⟨i,Finset.mem_inter.mpr ⟨by simp [eq],hi⟩⟩
      · exact ⟨j,Finset.mem_inter.mpr ⟨by simp [eq],hj⟩⟩
    exact hs _ (h.pieces.survives he eq)
  intro e he
  by_cases hm : e ∈ R
  · exact isTransversal_mono (Finset.subset_insert _ _) hr _ hm
  have ho := Finset.mem_sdiff.mpr ⟨he,hm⟩
  rw [h.arm.cut.lost] at ho
  simp only [Finset.mem_insert,Finset.mem_singleton] at ho
  rcases ho with rfl|rfl|rfl
  · exact ⟨u,Finset.mem_inter.mpr ⟨by simp,by simp⟩⟩
  · rcases hv with ⟨hi,_⟩|⟨_,ha⟩
    · exact ⟨i,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hi⟩⟩
    · exact ⟨a,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem ha⟩⟩
  · rcases hv with ⟨_,hb⟩|⟨hj,_⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hb⟩⟩
    · exact ⟨j,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hj⟩⟩

theorem extend (k : PA757.Four.Layout.Pick H x u p f t y z)
    (hs : IsTransversal (del H {x}) (insert u S)) (ht : t ∈ S) (hy : y ∈ S ∨ z ∈ S) :
    IsTransversal H (insert u S) := by
  obtain ⟨_,e,he,hxe,hue⟩ := adj_iff_incident.mp h.source.adj
  have ef : e ≠ f := fun eq => k.miss (eq ▸ hue)
  have eg : e ≠ {x,y,z} := fun eq => k.miss_u (eq ▸ hue)
  intro g hg
  by_cases hx : x ∈ g
  · rcases eq_of_three_of_deg h.source.dx.le he k.first k.second
      hxe k.incident (by simp) ef eg k.distinct hg hx with eq|eq|eq
    · exact ⟨u,Finset.mem_inter.mpr ⟨eq.symm ▸ hue,by simp⟩⟩
    · exact ⟨t,Finset.mem_inter.mpr ⟨eq.symm ▸ k.terminal,Finset.mem_insert_of_mem ht⟩⟩
    · rcases hy with hy|hz
      · exact ⟨y,Finset.mem_inter.mpr ⟨by simp [eq],Finset.mem_insert_of_mem hy⟩⟩
      · exact ⟨z,Finset.mem_inter.mpr ⟨by simp [eq],Finset.mem_insert_of_mem hz⟩⟩
  exact hs g (mem_del_of_not_mem hg hx)


theorem impossible : False := by
  obtain ⟨f,t,y,z,k⟩ := h.choose
  have hits : ∃ s, (s = y ∨ s = z) ∧ Selection D B i j a b t s := by
    rcases h.serve k with hy|hz
    · exact ⟨y,.inl rfl,hy⟩
    · exact ⟨z,.inr rfl,hz⟩
  obtain ⟨s,hs,T,P,hT,hP,hh,ht,hS⟩ := hits
  have hcombined := h.pieces.union hT hP
  have hr := h.restore hcombined.1 (hh.imp
    (fun c => ⟨Finset.mem_union_left _ c.1,Finset.mem_union_right _ c.2⟩)
    (fun c => ⟨Finset.mem_union_left _ c.1,Finset.mem_union_right _ c.2⟩))
  have htau := tau_le_card (h.extend k hr ht
    (hs.imp (fun e : s = y => e ▸ hS) (fun e : s = z => e ▸ hS)))
  have hcost := hcombined.2
  have h₁ := Finset.card_insert_le u (T ∪ P)
  have h₂ := h.source.stems.tau_eq
  have h₃ := h.arm.cut.drop
  have h₄ := h.pieces.tau_eq
  omega


end PlainCase

theorem Challenge.no222 (h : Challenge H M) : No222 H := by
  by_contra no
  obtain ⟨_,_,_,_,g⟩ := find_plain h no
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k⟩ := g.layout
  exact k.impossible

#print axioms Challenge.no222
end PA757.Review.Psi
