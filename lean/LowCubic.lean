module

public import CrossAux
public import LowSquare

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
At value two, identifying the component forced by a cubic corner of a leaf.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H F A B : System α} {x y v z p q r s : α}
    {e : Finset α} {b : α → ℕ} {M L : ℕ}

/-- All marks in a single star of incompatibilities force no cut. -/
theorem TerminalInheritance.star_free (ht : TerminalInheritance α M L)
    (he : Earlier α M) (ha : Allowed H) (hc : Connected H) (hb : Sufficient H b)
    (hm : H.card + 3 ≤ M) (hn : H.card < L) (hu : Excess H b ≤ 6)
    (hz : z ∈ verts H) (mz : 0 < b z)
    (hd : ∀ t ∈ verts H, 0 < b t → deg H t ≤ 2)
    (hi : ∀ t ∈ verts H, 0 < b t → t = z ∨ Incomp H z t) : CutFree H := by
  by_contra hcut
  obtain ⟨F,hs⟩ := he.splits ha hb (by omega) (by omega)
  have hzf : z ∈ verts F := hs.verts_eq.symm ▸ hz
  have hC : compOf F z ∈ comps F := mem_comps.mpr ⟨z,hzf,rfl⟩
  obtain ⟨t,htH,mt,hnt⟩ := hs.separates hcut _ hC
  rcases hi t htH mt with rfl|hit
  · exact hnt (mem_verts_compOf hzf)
  obtain ⟨C,hC,hzC,htC,_⟩ := ht ha hc hb hm hn hu hs hz htH mz mt (hd z hz mz) (hd t htH mt) hit
  exact hnt ((vertex_comp_unique hC hzC).symm ▸ htC)

/-- Three distinct marked points cost three occurrences. -/
theorem weight_three_points (hx : x ∈ verts H) (hy : y ∈ verts H) (hz : z ∈ verts H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (mx : 0 < b x) (my : 0 < b y)
    (mz : 0 < b z) : 3 ≤ weight H b := by
  have hs : ({x,y,z} : Finset α) ⊆ verts H :=
    Finset.insert_subset_iff.mpr ⟨hx,Finset.insert_subset_iff.mpr
      ⟨hy,Finset.singleton_subset_iff.mpr hz⟩⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset hs (f := b))
  rw [Finset.sum_insert (by simp [hxy,hxz]),Finset.sum_pair hyz]
  omega

theorem LowOne.two_partners (h : LowOne H M) (ha : InA H)
    (hm : H.card + 3 ≤ M) (hu : U H ≤ 1)
    (hy : y ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H) (hpq : p ≠ q)
    (ip : Incomp H y p) (iq : Incomp H y q) :
    deg H y = 1 ∧ ({y,p,q} : Finset α) ∈ H := by
  obtain ⟨hyp,e,he,hye,hpe,d⟩ := h.outside hu hm hy hp ip
  obtain ⟨hyq,f,hf,hyf,hqf,d'⟩ := h.outside hu hm hy hq iq
  have dy : deg H y = 1 := by
    by_contra hny
    have dp := d.resolve_left hny
    have dq := d'.resolve_left hny
    have hef : e ≠ f := fun h' => by
      have := h.corner hu he hpe (h'.symm ▸ hqf) hpq dp
      omega
    exact Finset.disjoint_left.mp (h.separated hu he hf hef hpe hqf dp dq) hye hyf
  have heq := leaf_only dy he hye hf hyf
  refine ⟨dy,?_⟩
  rw [tri_eq_of_subset (ha.1.card3 _ he) hye hpe (heq ▸ hqf) hyp hyq hpq]
  exact he

theorem TerminalInheritance.cross_free (ht : TerminalInheritance α M L)
    (he : Earlier α M) (ha : Allowed H) (hf : F ⊆ H)
    (hb : Sufficient F (remark H F 0))
    (hm : F.card + 3 ≤ M) (hn : F.card < L) (hu : Excess F (remark H F 0) ≤ 6)
    (hA : A ∈ comps F) (hz : z ∈ verts A) (mz : 0 < remark H F 0 z)
    (hi : ∀ t ∈ verts A, 0 < remark H F 0 t → t = z ∨ Incomp A z t) :
    CutFree A := by
  have hcard := Finset.card_le_card (isClosedIn_of_mem_comps hA).1
  have hF := ha.mono hf
  apply ht.star_free he (hF.component hA) (connected_component hF.inA hA)
    (hb.component hA) (by omega) (by omega) _ hz (by rwa [restrictMarks_apply hz])
  · intro t ht mt
    rw [restrictMarks_apply ht] at mt
    exact Cross.deg_at_mark ha hf hA ht mt
  · intro t ht mt
    rw [restrictMarks_apply ht] at mt
    exact hi t ht mt
  · rw [excess_restrict]
    exact (he.component_budget hF hb (by omega) hA).trans hu

theorem CrossCase.low_corner (h : CrossCase H x v y A B p q r s)
    (ht : TerminalInheritance α M L) (hl : Low α M L) (he : Earlier α M)
    (ha : Allowed H) (hc : CutFree H) (hm : H.card + 2 ≤ M) (hn : H.card < L)
    (hu : U H ≤ 2) (dx : deg H x = 1) (dv : deg H v = 3) :
    CubicCorner H v y := by
  obtain ⟨⟨hvx,_⟩,_,⟨hyp,_,hyq,_⟩,⟨_,hpq,_⟩,_⟩ := h.star.distinct ha.inA.1
  have hv := mem_verts_of_mem h.star.mem₁ (show v ∈ _ by simp)
  have hf := del_strict hv
  have hb := hc.remark hf
  have hF := ha.mono hf.1
  have hcard := Finset.card_lt_card hf
  have cardA := Finset.card_le_card (isClosedIn_of_mem_comps h.left).1
  have cardB := Finset.card_le_card (isClosedIn_of_mem_comps h.right).1
  have hk : ncomp (del H {v}) = 2 := by
    rw [ncomp_eq_card_comps,h.components,Finset.card_pair h.ne]
  have hpos := Finset.card_pos.mpr (show (isolates H {v}).Nonempty from
    ⟨x,leaf_isolated dx h.star.mem₁ (by simp) (by simp) hvx.symm⟩)
  obtain ⟨_,h1,_⟩ := he.one_del ha hc (by omega) hv
  have huF : Excess (del H {v}) (remark H (del H {v}) 0) ≤ 3 := by omega
  have my := (h.marksA y h.yA).mpr (Or.inl rfl)
  have mp := (h.marksA p h.pA).mpr (Or.inr (Or.inl rfl))
  have mq := (h.marksA q h.qA).mpr (Or.inr (Or.inr rfl))
  have mr := (h.marksB r h.rB).mpr (Or.inl rfl)
  have hcA := ht.cross_free he ha hf.1 hb (by omega) (by omega) (by omega) h.left h.yA my
    (by
      intro t ht mt
      rcases (h.marksA t ht).mp mt with h'|rfl|rfl
      · exact Or.inl h'
      · exact Or.inr h.ip
      · exact Or.inr h.iq)
  have hcB := ht.cross_free he ha hf.1 hb (by omega) (by omega) (by omega) h.right h.rB mr
    (by
      intro t ht mt
      rcases (h.marksB t ht).mp mt with h'|rfl
      · exact Or.inl h'
      · exact Or.inr h.irs)
  have lowA := hl (hF.component h.left) hcA (by omega)
  have lowB := hl (hF.component h.right) hcB (by omega)
  have hpA : ¬ U A ≤ 0 := fun hh => prescribe_pair_iff.mp (lowA.pair hh h.yA h.pA) h.ip
  have hpB : ¬ U B ≤ 0 := fun hh => prescribe_pair_iff.mp (lowB.pair hh h.rB h.sB) h.irs
  have hwA := weight_three_points h.yA h.pA h.qA hyp hyq hpq my mp mq
  have hwB := (hb.component h.right).two_le_weight
  rw [ncomp_of_mem_comps h.right,weight_restrictMarks] at hwB
  have hsum := (he.components_budget hF hb (by omega) h.left h.right h.ne).trans huF
  rw [Excess_eq,Excess_eq,ncomp_of_mem_comps h.left,ncomp_of_mem_comps h.right] at hsum
  have huA : U A = 1 := by omega
  obtain ⟨dy,hy⟩ := lowA.two_partners (hF.component h.left).inA (by omega) huA.le
    h.yA h.pA h.qA hpq h.ip h.iq
  refine ⟨by rw [h.degree,dy], hk, A,h.left,h.yA,hcA,huA,dy,?_⟩
  intro e he' hye t hte hty
  have hty' := mem_verts_of_mem he' hte
  have htf := verts_mono (isClosedIn_of_mem_comps h.left).1 hty'
  refine ⟨?_,lowA.corner huA.le he' hye hte hty.symm dy⟩
  rw [← deg_mem_iff,← Nat.zero_add (deg _ _)]
  have : 0 < remark H (del H {v}) 0 t := by
    apply (h.marksA t hty').mpr
    rw [leaf_only dy hy (by simp) he' hye] at hte
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hte
  rwa [remark_apply htf,Pi.zero_apply] at this

end PA757
