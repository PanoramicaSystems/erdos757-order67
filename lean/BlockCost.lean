import AddCold
/- The block of eight triples, with the cost at 622.
   The incidence and transversal arguments adapt FourCost and FourRows.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi.ColdSet
variable {H F : sys} {I T : link} {m : ℝ → ℕ} {a b c d e f i j k l x y z : ℝ} {M : ℕ}
private theorem restore (h : ∀ e ∈ H \ F, (e ∩ T).Nonempty)
    {P : link} (hp : IsTransversal F P) :
    IsTransversal H (T ∪ P) := by
  intro e he
  by_cases heF : e ∈ F
  · exact isTransversal_mono Finset.subset_union_right hp e heF
  obtain ⟨x,hx⟩ := h e (Finset.mem_sdiff.mpr ⟨he,heF⟩)
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_union_left _ hxt⟩⟩

private theorem save (h : ∀ e ∈ H \ F, (e ∩ T).Nonempty) (hc : T.card = 3)
    (ha : a ∈ T) (av : Available F a) : tau H ≤ tau F + 2 := by
  obtain ⟨P,hp,haP⟩ := av
  have h₁ := tau_le_card (restore h hp.1)
  have h₂ := Finset.card_union_add_card_inter T P
  have h₃ := Finset.card_pos.mpr (show (T ∩ P).Nonempty from
    ⟨a,Finset.mem_inter.mpr ⟨ha,haP⟩⟩)
  have := hp.2
  omega

theorem exhaust (r : ColdSet H m I) (he : Prior M) (size : H.card < M)
    (h4 : I.card = 4) (cost0 : cost H m ≤ 622)
    (hc : T.card = 3) (ha : a ∈ T)
    (h : ∀ e ∈ H \ del H I, (e ∩ T).Nonempty)
    (hn : 8 ≤ (H \ del H I).card)
    (hl : 4 ≤ (isolates H I).card)
    (hl' : a ∉ verts (del H I) → 5 ≤ (isolates H I).card)
    (hm : ∀ e ∈ H \ del H I, ∀ x ∈ e, x ∈ verts (del H I) → x ∈ ({a,f} : link)) :
    False := by
  let F := del H I
  have hs : F ⊆ H := del_subset H I
  have hd : Allowed F := r.a.mono hs
  let Q := pins (verts F ∩ {a,f})
  have hw : Sufficient F Q := by
    apply remark_pins (r.s.remark hs)
    intro x hx hpx
    have hxi : x ∉ I := Finset.disjoint_left.mp (disjoint_verts_del H I) hx
    have h0 : m x = 0 := by by_contra! hh; exact hxi (r.pos x (by omega))
    rw [remark_apply hx,h0,zero_add] at hpx
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp (mem_verts_of_deg_pos hpx)
    exact hm e he x hxe hx
  have hsize := (Finset.card_le_card hs).trans_lt size
  have non := he.nonneg hd hw hsize
  have hbound : weight F Q ≤ 2 := by
    unfold Q
    rw [pins_card,← Finset.inter_assoc, Finset.inter_self]
    exact (Finset.card_le_card Finset.inter_subset_right).trans
      (by simpa using Finset.card_insert_le a ({f}:link))
  obtain ⟨P,hp,-⟩ := exists_tauSet hd.inA.edges_nonempty
  have ht := tau_le_card (restore h hp.1)
  have ht' := hp.2
  have hsum := Finset.card_union_le T P
  have hh := Finset.card_sdiff_add_card_eq_card hs
  have hv := card_verts_eq_del r.sub
  have hj := J_loss hs
  rw [removed_count r.sub] at hj
  have hw4 := r.w
  have hres : tau F + 3 ≤ tau H ∧ cost F Q ≤ 143 ∧ (isolates H I).card = 4 := by
    unfold cost at cost0 non ⊢
    dsimp only [F] at *
    omega
  have hax : a ∈ verts F := by by_contra h; have := hl' h; omega
  have av := he.avail hd hw hsize.le (hres.2.1.trans (by decide)) _ hax
  have : tau H ≤ tau F + 2 := save h hc ha av
  have := hres.1
  omega

private theorem sub_four {U : link} (hi : i ∈ U) (hj : j ∈ U)
    (hk : k ∈ U) (hl : l ∈ U) : ({i,j,k,l} : link) ⊆ U :=
  Finset.insert_subset_iff.mpr ⟨hi, Finset.insert_subset_iff.mpr
    ⟨hj,Finset.insert_subset_iff.mpr ⟨hk,Finset.singleton_subset_iff.mpr hl⟩⟩⟩

private theorem card_four (h : D4 i j k l) : ({i,j,k,l} : link).card = 4 :=
  Finset.card_eq_four.mpr ⟨i,j,k,l,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,rfl⟩

private theorem meets_row {T U : link}
    (hi : i ∈ I) (h : a ∈ T ∨ b ∈ T)
    (ha : a ∈ verts (del H I) → a ∈ U) (hb : b ∈ verts (del H I) → b ∈ U) :
    (({i,a,b} : link) ∩ T).Nonempty ∧
    ∀ x ∈ ({i,a,b} : link), x ∈ verts (del H I) → x ∈ U := by
  constructor
  · rcases h with ha'|hb'
    · exact ⟨a,Finset.mem_inter.mpr ⟨by simp,ha'⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨by simp,hb'⟩⟩
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact (Finset.disjoint_left.mp (disjoint_verts_del H I) hx' hi).elim
  · exact ha hx'
  · exact hb hx'

theorem no_block (r : ColdSet H m I) (g : Marks H I)
    (he : Prior M) (size : H.card < M) (h4 : I.card = 4) (cost0 : cost H m ≤ 622)
    (block : g.graph.Block (fun p => p ∈ I)) : False := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,h₄,a,b,c,d,e,f,h₆,ia,ic,ja,jb,kb,ke,lc,ld⟩ := block
  have hI := Finset.eq_of_subset_of_card_le (sub_four hi hj hk hl)
    (by rw [card_four h₄,h4])
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := h₄
  obtain ⟨ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef⟩ := h₆
  obtain ⟨di,ri⟩ := g.row ia ic ac ad
  obtain ⟨dj,rj⟩ := g.row ja jb ab ae
  obtain ⟨dk,rk⟩ := g.row kb ke be bf
  obtain ⟨dl,rl⟩ := g.row lc ld cd cf
  have bi := g.saturated (g.graph.rev ia) jb kb ij ik jk
  have ci := g.saturated ic (g.graph.rev ja) lc ij il jl
  have di' := g.saturated (g.graph.rev ic) (g.graph.rev kb) ld ik il kl
  have ei := g.saturated (g.graph.rev jb) ke (g.graph.rev lc) jk jl kl
  have his : 4 ≤ (isolates H I).card := by
    rw [← card_four (show D4 b c d e from ⟨bc,bd,be,cd,ce,de⟩)]
    exact Finset.card_le_card (sub_four bi ci di' ei)
  have hh : 8 ≤ (H \ del H I).card := by
    apply g.lost_count _ h4
    intro x hx
    rw [← hI] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have bar : ∀ {x}, x ∈ isolates H I → x ∈ verts (del H I) → x ∈ ({a,f} : link) :=
    fun hx h => ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 h).elim
  have row : ∀ t ∈ H \ del H I, (t ∩ {a,d,e}).Nonempty ∧
      ∀ x ∈ t, x ∈ verts (del H I) → x ∈ ({a,f} : link) := by
    intro t ht
    obtain ⟨htH,htF⟩ := Finset.mem_sdiff.mp ht
    have hn : ¬ Disjoint t I := fun hs => htF (Finset.mem_filter.mpr ⟨htH,hs⟩)
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp hn
    rw [← hI] at hp'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp'
    rcases hp' with rfl|rfl|rfl|rfl
    · rcases ri t htH hp with rfl|rfl
      · exact meets_row hi (by simp) (by simp) (bar bi)
      · exact meets_row hi (by simp) (bar ci) (bar di')
    · rcases rj t htH hp with rfl|rfl
      · exact meets_row hj (by simp) (by simp) (bar ci)
      · exact meets_row hj (by simp) (bar bi) (bar ei)
    · rcases rk t htH hp with rfl|rfl
      · exact meets_row hk (by simp) (bar bi) (bar di')
      · exact meets_row hk (by simp) (bar ei) (by simp)
    · rcases rl t htH hp with rfl|rfl
      · exact meets_row hl (by simp) (bar ci) (bar ei)
      · exact meets_row hl (by simp) (bar di') (by simp)
  have his' : a ∉ verts (del H I) → 5 ≤ (isolates H I).card := by
    intro hn
    have hai : a ∈ isolates H I := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨mem_verts_of_mem ia.2 (by simp),hn⟩,g.outside ia⟩
    have sub := Finset.insert_subset_iff.mpr ⟨hai,sub_four bi ci di' ei⟩
    have hh := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [ab,ac,ad,ae]),
      card_four (show D4 b c d e from ⟨bc,bd,be,cd,ce,de⟩)] at hh
    exact hh
  exact r.exhaust he size h4 cost0 (T := {a,d,e}) (Finset.card_eq_three.mpr ⟨a,d,e,ad,ae,de,rfl⟩)
    (by simp) (fun t ht => (row t ht).1) hh his his' (fun t ht => (row t ht).2)


theorem nonsep (r : ColdSet H m I) (g : Marks H I)
    (he : Prior M) (size : H.card + 1 < M) (h4 : I.card = 4) (cost0 : cost H m ≤ 605) : False :=
  r.no_block g he (by omega) h4 (by omega)
    (g.block r.a.inA.2 h4 (r.forbidden g he size cost0 h4))

#print axioms nonsep
end PA757.Review.Psi.ColdSet
