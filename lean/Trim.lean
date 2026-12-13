import ReplaceCost
/- Local §6. Accounting at the support of a leaf.
   Structural details adapted from FourSupport and ColdCore.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R H F : sys} {u v w i a j b x y : ℝ} {M N : ℕ} {e f g X : link}

theorem Narrow.any_loss {k : ℕ} (h : Narrow H X k) (hs : F ⊆ H) :
    J H ≤ J F + k + ((verts H \ verts F) \ X).card := by
  obtain ⟨T,ht,eq⟩ := best H
  have sub : T \ verts F ⊆ (T ∩ X) ∪ ((verts H \ verts F) \ X) := by
    intro x hx
    obtain ⟨hT,hn⟩ := Finset.mem_sdiff.mp hx
    by_cases hh : x ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hT,hh⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨ht.sub hT,hn⟩,hh⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := h _ ht
  have := pack_loss ht hs
  omega

theorem Light.all_bad (l : Light M N) (he : Prior M) (ha : Allowed H) {d : ℝ → ℕ}
    (hb : Sufficient H d) (hm : H.card + 2 < M) (hn : H.card + 2 ≤ N)
    (lm : LowMarks H d) (hu : ∀ x ∈ anchors H d, ¬ Available H x) :
    379 * (ncomp H : ℤ) ≤ cost H d := by
  apply le_trans _ (sum_cost ha.inA d)
  rw [ncomp_eq_card_comps]
  calc
    _ = ∑ _C ∈ comps H, (379 : ℤ) := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro C hc
      obtain ⟨x,hx,y,hy,hne⟩ := component_two_anchors hb hc
      obtain ⟨hx,bx⟩ := mem_anchors.mp hx
      obtain ⟨hy,by'⟩ := mem_anchors.mp hy
      have hcl := isClosedIn_of_mem_comps hc
      have hsize := Finset.card_le_card hcl.1
      have hxH := verts_mono hcl.1 hx
      have hyH := verts_mono hcl.1 hy
      rw [← cost_restrict C d]
      exact (l.bad_two he (ha.component hc) (hb.component hc) (lm.piece hc)
        (by omega) (by omega) hx hy hne (by rw [restrictMarks_apply hx]; exact bx)
        (by rw [restrictMarks_apply hy]; exact by')
        (fun hv => hu x (mem_anchors.mpr ⟨hxH,bx⟩) (closed_available_lift ha.inA hcl hv))
        (fun hv => hu y (mem_anchors.mpr ⟨hyH,by'⟩) (closed_available_lift ha.inA hcl hv))).1

theorem trim_cut (he : Prior M) (ha : Allowed K) (hc : CutFree K)
    (hs : K.card ≤ M) (hu : val K ≤ 107)
    (h : ({u,v,w} : link) ∈ K)
    (du : deg K u = 1) (dv : deg K v = 2) (dw : deg K w = 2) :
    ∃ i a j b, CornerCut K (del K {v,w}) {u,v,w} {v,i,a} {w,j,b} := by
  obtain ⟨uv,uw,vw⟩ := triple_ne ha.inA.1 h
  have hv := mem_verts_of_mem h (show v ∈ ({u,v,w} : link) by simp)
  have hw := mem_verts_of_mem h (show w ∈ ({u,v,w} : link) by simp)
  obtain ⟨f,hf,hvf,nf⟩ := exists_other_edge dv h (by simp)
  obtain ⟨g,hg,hwg,ng⟩ := exists_other_edge dw h (by simp)
  have fg : f ≠ g := by
    intro eq
    exact nf (eq_of_two_common ha.inA.1 hf h vw hvf (eq.symm ▸ hwg) (by simp) (by simp))
  let X : link := {v,w}
  let F := del K X
  let t : link := {u,v,w}
  have hX : X ⊆ verts K :=
    Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hw⟩
  have hF := del_ssubset hX (Finset.insert_nonempty _ _)
  have h₁ : u ∈ isolates K X := by
    apply isolated_of_meets (mem_verts_of_mem h (by simp)) (by simp [X,uv,uw])
    intro d hd hud
    rw [leaf_only du h (by simp) hd hud]
    exact ⟨v,Finset.mem_inter.mpr ⟨by simp,by simp [X]⟩⟩
  have hcut : K \ F = {t,f,g} := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdK,hn⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨x,hxd,hx⟩ := Finset.not_disjoint_iff.mp (show ¬ Disjoint d X from
        fun hp => hn (Finset.mem_filter.mpr ⟨hdK,hp⟩))
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · rcases eq_of_two_of_deg dv.le h hf (by simp) hvf nf.symm hdK hxd with eq|eq <;>
          simp [eq,t]
      · rcases eq_of_two_of_deg dw.le h hg (by simp) hwg ng.symm hdK hxd with eq|eq <;>
          simp [eq,t]
    · intro hd
      have lost : ∀ {p : ℝ}, p ∈ X → ∀ {o}, o ∈ K → p ∈ o → o ∈ K \ F :=
        fun {_} hp {_} ho hpo => Finset.mem_sdiff.mpr ⟨ho,fun hm =>
          Finset.disjoint_left.mp (Finset.mem_filter.mp hm).2 hpo hp⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl
      · exact lost (p := v) (by simp [X]) h (by simp [t])
      · exact lost (by simp [X]) hf hvf
      · exact lost (by simp [X]) hg hwg
  have hτ : tau K = tau F + 2 := by
    have hp : CanPrescribe K {v,w} := by
      apply prescribe_pair_iff.mpr
      intro hi
      have hp := (Narrow.edge h (show ({v,w}:link) ⊆ {u,v,w} from Finset.subset_insert _ _)).incomp
        ha.inA hv hw vw hi
      have hn := Finset.card_pos.mpr (show (isolates K X).Nonempty from ⟨u,h₁⟩)
      have := deleted he ha hc hs hX (Finset.insert_nonempty _ _)
      dsimp only [X] at *
      omega
    have hh := (canPrescribe_iff ha.inA).mp hp
    rwa [Finset.card_pair vw] at hh
  obtain ⟨i,a,-,-,-,hf'⟩ := exists_eq_triple (ha.inA.1.card3 _ hf) hvf
  obtain ⟨j,b,-,-,-,hg'⟩ := exists_eq_triple (ha.inA.1.card3 _ hg) hwg
  refine ⟨i,a,j,b,?_⟩
  rw [←hf',←hg']
  exact ⟨hF,hcut,⟨v,Finset.mem_inter.mpr ⟨by simp,hvf⟩⟩,⟨w,Finset.mem_inter.mpr
    ⟨by simp,hwg⟩⟩,⟨nf.symm,ng.symm,fg⟩,
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp h₁).1,removed_subset hX⟩,by
      rw [Finset.sum_insert (by simp [uv,uw]),Finset.sum_pair vw,du,dv,dw]; decide,hτ⟩

theorem trim_ends (ha : InA K)
    (h : CornerCut K R {u,v,w} {v,i,a} {w,j,b})
    (hgone : verts K \ verts R = {u,v,w}) :
    anchors R (remark K R 0) = {i,a,j,b} := by
  have away : ∀ {t : link} {y z : ℝ}, t ∈ K → ({u,v,w} : link) ≠ t →
      y ∈ ({u,v,w} : link) → y ∈ t → y ≠ z → z ∈ t →
      z ∈ verts R := by
    intro t y z ht hn hy hyt yz hz
    by_contra hzr
    have hzs : z ∈ ({u,v,w} : link) := hgone ▸
      (Finset.mem_sdiff.mpr ⟨mem_verts_of_mem ht hz,hzr⟩ : z ∈ verts K \ verts R)
    exact hn (eq_of_two_common ha.1 h.edges.1 ht yz hy hzs hyt hz)
  obtain ⟨vi,va,-⟩ := triple_ne ha.1 h.edges.2.1
  obtain ⟨wj,wb,-⟩ := triple_ne ha.1 h.edges.2.2
  have hv : ({i,a,j,b} : link) ⊆ verts R :=
    Finset.insert_subset_iff.mpr
      ⟨away h.edges.2.1 h.distinct.1 (by simp) (by simp) vi (by simp),
      Finset.insert_subset_iff.mpr
        ⟨away h.edges.2.1 h.distinct.1 (by simp) (by simp) va (by simp),
        Finset.insert_subset_iff.mpr
          ⟨away h.edges.2.2 h.distinct.2.1 (by simp) (by simp) wj (by simp),
          Finset.singleton_subset_iff.mpr
            (away h.edges.2.2 h.distinct.2.1 (by simp) (by simp) wb (by simp))⟩⟩⟩
  ext x
  rw [mem_anchors]
  constructor
  · rintro ⟨hx,hp⟩
    rw [remark_apply hx,Pi.zero_apply,zero_add,deg_mem_iff,in_verts_iff,h.lost] at hp
    have hn : x ∉ ({u,v,w} : link) := fun hx' => (Finset.mem_sdiff.mp (h.gone hx')).2 hx
    obtain ⟨t,ht,hxt⟩ := hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact (hn hxt).elim
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hn hxt ⊢
      tauto
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hn hxt ⊢
      tauto
  · intro hx
    refine ⟨hv hx,?_⟩
    rw [remark_apply (hv hx),Pi.zero_apply,zero_add,deg_mem_iff,in_verts_iff,h.lost]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hx|hx|hx|hx
    · exact ⟨{v,i,a},by simp,by simp [hx]⟩
    · exact ⟨{v,i,a},by simp,by simp [hx]⟩
    · exact ⟨{w,j,b},by simp,by simp [hx]⟩
    · exact ⟨{w,j,b},by simp,by simp [hx]⟩

theorem Light.extra (l : Light M N) (he : Prior M) (ha : Allowed K) (hc : CutFree K)
    (hm : K.card ≤ M) (hn : K.card ≤ N) (hu : val K ≤ 107)
    (h : CornerCut K R e f g) (hx : x ∈ (verts K \ verts R) \ e)
    (u0 : u ∈ e) (du : deg K u = 1) : 2 ≤ deg K x := by
  obtain ⟨hx,hxe⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hv,hnot⟩ := Finset.mem_sdiff.mp hx
  have := one_le_deg hv
  by_contra! hh
  have dx : deg K x = 1 := by omega
  obtain ⟨t,ht,hxt⟩ := in_verts_iff.mp hv
  have tne : e ≠ t := fun eq => hxe (eq.symm ▸ hxt)
  have ds := l.separated he ha hc hm hn hu h.edges.1 ht tne u0 hxt du dx
  have ht' : t ∈ K \ R := Finset.mem_sdiff.mpr ⟨ht,fun ht => hnot (mem_verts_of_mem ht hxt)⟩
  rw [h.lost] at ht'
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
  rcases ht' with rfl|rfl|rfl
  · exact tne rfl
  · exact Finset.not_disjoint_iff_nonempty_inter.mpr h.incidentL ds
  · exact Finset.not_disjoint_iff_nonempty_inter.mpr h.incidentR ds

theorem Light.trim (l : Light M N) (he : Prior M) (ha : Allowed K) (hc : CutFree K)
    (hm : K.card ≤ M) (hn : K.card ≤ N) (hu : val K ≤ 107)
    (h : CornerCut K R e f g) (u0 : u ∈ e) (du : deg K u = 1) :
    verts K \ verts R = e ∧ K.card = R.card + 3 ∧ Connected R ∧
      weight R (remark K R 0) = 4 ∧ J K ≤ J R + 1 ∧
      cost R (remark K R 0) ≤ val K + 515 := by
  let Z := (verts K \ verts R) \ e
  have hs := h.sub.1
  have hr := ha.mono hs
  have sz := Finset.card_sdiff_add_card_eq_card hs
  rw [h.lost_size] at sz
  have he3 := ha.inA.1.card3 _ h.edges.1
  have hv := Finset.card_sdiff_add_card_eq_card (verts_mono hs)
  have hh := Finset.card_sdiff_add_card_eq_card h.gone
  have hl := (Narrow.edge h.edges.1 (Finset.Subset.refl _)).any_loss hs
  have hw := h.weight ha.inA
  have ht := h.drop
  have hd : 2 * Z.card ≤ ∑ x ∈ Z, deg K x := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Z) (f:=fun _ => 2)
      (g:=deg K) (fun _ hx => l.extra he ha hc hm hn hu h hx u0 du)
  have hp := l.all_bad he hr (hc.remark h.sub) (by omega) (by omega)
    ((low_zero K).remarkable ha hs) h.bad
  have upper : cost R (remark K R 0) + 250*Z.card ≤ val K + 515 := by
    rw [val_eq]
    unfold cost
    dsimp only [Z] at *
    omega
  have nz : (anchors R (remark K R 0)).Nonempty := by
    have := h.contacts ha.inA
    dsimp only [Z] at *
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := nz
  have hk : 0 < ncomp R := by
    rw [ncomp_eq_card_comps]
    exact Finset.card_pos.mpr ⟨compOf R x,mem_comps.mpr ⟨x,anchors_vertices hx,rfl⟩⟩
  have eq : verts K \ verts R = e := Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (show Z.card = 0 by omega))) h.gone
  rw [eq,Finset.sdiff_self,Finset.card_empty] at hl
  rw [eq,Finset.sdiff_self,Finset.sum_empty] at hw
  exact ⟨eq,by omega,connected_of_ncomp hr.inA (by omega),by omega,by omega,by omega⟩

#print axioms trim_cut
#print axioms Light.trim
end PA757.Review.Psi
