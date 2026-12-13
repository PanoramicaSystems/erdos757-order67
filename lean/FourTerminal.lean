module

public import FourCandidate

/-!
Pan Arabica Systems, private, 12 December 2026.
Terminal degrees and nonadjacency after the leaf replacement.
-/
@[expose] public section
open E757
namespace PA757.Four.Layout
open Cycles
variable {α : Type*} [DecidableEq α] {H R L D B C : System α}
    {x u v w i a j b p q t y z : α}
    (h : Layout H R L D B x u v w i a j b p q)
include h

theorem leafD : LeafSide D q i j H.card :=
  ⟨h.pieces.d_low,t31 h.pieces.inD,h.pieces.q_leaf,
    h.pieces.low_for h.pieces.hd (by simp),h.pieces.low_for h.pieces.hd (by simp)⟩

theorem leafB [Infinite α] : LeafSide B p a b H.card := by
  obtain ⟨ia,_,ib,aj,ab,jb⟩ := h.source.distinct h.arm
  obtain ⟨he,hd⟩ := h.pieces.support (by simp) (by simp) ia.symm aj ib.symm jb.symm ab
  exact ⟨h.pieces.b_low,he,hd,h.pieces.low_for h.pieces.hb (by simp),
    h.pieces.low_for h.pieces.hb (by simp)⟩

theorem survives (ht : (adjGraph H).Adj x t) (htu : t ≠ u) : t ∈ verts R := by
  have hx := h.source
  have hd := neighbor_loss hx.min.allowed.inA.1 ht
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
    rw [(hx.cd x hx.dx).verts_eq]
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
    have hm' : t ∈ ({i,j,p} : Finset α) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm ⊢
      tauto
    exact (deg_erase_add_one h.pieces.old hm').le
  next => exact (Nat.add_zero _).trans_le (deg_mono (Finset.erase_subset _ _) _)


theorem terminal (ht : (adjGraph H).Adj x t) (htu : t ≠ u) (htp : t ≠ p) :
    Terminal D q i j t ∨ Terminal B p a b t := by
  have hr := h.survives ht htu
  have tq : t ≠ q := fun eq => h.pieces.fresh (eq ▸ hr)
  have htL := h.pieces.kept hr
  have h₁ := h.source.min.allowed.subcubic t
  have h₂ := neighbor_loss h.source.min.allowed.inA.1 ht
  have h₃ := deg_split h.arm.cut.sub.1 t
  have h₄ := h.inherited hr
  have limit : t ∈ ({i,a,j,b} : Finset α) → deg L t ≤ 1 := by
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
  · have hsub : ∀ t ∈ verts R, t ∈ e → t ∈ ({i,j,p} : Finset α) := by
      intro t ht hte
      have hne : t ≠ q := fun htq => h.pieces.fresh (htq ▸ ht)
      simp only [eq,Finset.mem_insert,Finset.mem_singleton] at hte ⊢
      tauto
    exact inc h.pieces.old (hsub _ hy hye) (hsub _ hz hze) yz
  exact inc (Finset.mem_of_mem_erase (h.pieces.fromR heL eq)) hye hze yz

theorem pair_nonadj (hc : C ∈ comps L) (hy : y ∈ verts R) (hz : z ∈ verts R)
    (he : ({x,y,z} : Finset α) ∈ H) : ¬ (adjGraph C).Adj y z := by
  intro ha
  obtain ⟨yz,f,hf,hyf,hzf⟩ := adj_iff_incident.mp (h.old_pair hc hy hz ha)
  have hf' := h.arm.cut.sub.1 hf
  have eq := eq_of_two_common h.source.min.allowed.inA.1 he (del_subset _ _ hf')
    yz (by simp) (by simp) hyf hzf
  exact Finset.disjoint_singleton_right.mp (Finset.mem_filter.mp hf').2
    (show x ∈ f by rw [←eq]; simp)


structure Pick (H : System α) (x u p : α) (f : Finset α) (t y z : α) : Prop where
  first : f ∈ H
  incident : x ∈ f
  terminal : t ∈ f
  miss : u ∉ f
  xt : x ≠ t
  tp : t ≠ p
  second : ({x,y,z} : Finset α) ∈ H
  miss_u : u ∉ ({x,y,z} : Finset α)
  miss_p : p ∉ ({x,y,z} : Finset α)
  distinct : f ≠ {x,y,z}

theorem choose : ∃ f t y z, Pick H x u p f t y z := by
  have hl := h.source.min.allowed.inA.1
  obtain ⟨xu,e,he,hxe,hue⟩ := adj_iff_incident.mp h.source.adj
  obtain ⟨c,d,hf,fe,_⟩ := exists_third_edge hl h.source.dx he he hxe hxe
  obtain ⟨r,s,hg,ge,gf⟩ := exists_third_edge hl h.source.dx he hf hxe (by simp)
  have avoids : ∀ {e'}, e' ∈ H → e' ≠ e → x ∈ e' → u ∉ e' :=
    fun {_} he' hn hx hu => hn (eq_of_two_common hl he' he xu hx hu hxe hue)
  have use_pair : ∀ {f y z}, f ∈ H → f ≠ e → x ∈ f →
      ({x,y,z} : Finset α) ∈ H → ({x,y,z} : Finset α) ≠ e →
      f ≠ {x,y,z} → p ∉ ({x,y,z} : Finset α) → ∃ t, Pick H x u p f t y z := by
    intro f y z hF nF hx hG nG fg hp
    have hn : ¬ f ⊆ ({x,p} : Finset α) := by
      intro hs
      have hcount := Finset.card_le_card hs
      rw [hl.card3 _ hF] at hcount
      have := Finset.card_insert_le x ({p} : Finset α)
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨t,ht,ht'⟩ := Finset.not_subset.mp hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht'
    exact ⟨t,hF,hx,ht,avoids hF nF hx,Ne.symm ht'.1,ht'.2,hG,
      avoids hG nG (by simp),hp,fg⟩
  by_cases hp : p ∈ ({x,c,d} : Finset α)
  · have hx : x ≠ p := by
      have hk := verts_mono h.arm.cut.sub.1 h.pieces.inR
      rw [(h.source.cd x h.source.dx).verts_eq] at hk
      exact (Finset.mem_erase.mp hk).1.symm
    have hn : p ∉ ({x,r,s} : Finset α) :=
      fun hpg => gf (eq_of_two_common hl hg hf hx (by simp) hpg (by simp) hp)
    obtain ⟨t,ht⟩ := use_pair hf fe (by simp) hg ge gf.symm hn
    exact ⟨_,_,_,_,ht⟩
  obtain ⟨t,ht⟩ := use_pair hg ge (by simp) hf fe gf hp
  exact ⟨_,_,_,_,ht⟩


theorem serve [Infinite α] {f : Finset α} (k : Pick H x u p f t y z) :
    Selection D B i j a b t y ∨ Selection D B i j a b t z := by
  obtain ⟨xy,xz,yz⟩ := triple_ne h.source.min.allowed.inA.1 k.second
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
  exact h.leafD.serve h.leafB h.pieces.total (h.terminal ht tu k.tp)
    (h.terminal yt yu yp) (h.terminal zt zu zp) yz
    (h.pair_nonadj h.pieces.hd ty tz k.second) (h.pair_nonadj h.pieces.hb ty tz k.second)

end PA757.Four.Layout
