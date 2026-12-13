import SupportStep
/- The three terminal leaves. Reuse the incidence argument of ColdStar.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
structure OldStar (H F : sys) (I : link) (b : ℝ → ℕ) (w x p y q z r : ℝ) : Prop where
  core : ColdSet H b I
  leaves : ∀ t ∈ I, deg H t = 1
  star : Star3 H w x p y q z r
  old : I = {x,y,z}
  partner : ({p,q,r} : link) ∈ H
  residual : F = del H {w}
  card3 : I.card = 3

namespace OldStar
variable {H F : sys} {I : link} {b : ℝ → ℕ} {x y z w p q r : ℝ} {M N : ℕ} {e : link}
  (s : OldStar H F I b w x p y q z r)
include s
theorem center : w ∈ verts H := deg_mem_iff.mp (by rw [s.star.deg_eq]; decide)

theorem strict : F ⊂ H := s.residual.symm ▸ del_strict s.center

theorem allowed : Allowed F := s.core.a.mono s.strict.1

theorem enough : Sufficient F (remark H F b) := s.core.s.remark s.strict.1

theorem isolated : I ⊆ isolates H {w} := by
  obtain ⟨⟨hwx,_,hwy,_,hwz,_⟩,_⟩ := s.star.distinct s.core.a.inA.1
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
  have hmark := s.core.pos t (Nat.pos_of_ne_zero hn)
  have hi := s.isolated hmark
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 (s.residual ▸ ht)

theorem survives : ({p,q,r} : link) ∈ F := by
  obtain ⟨⟨_,hwp,_,hwq,_,hwr⟩,_⟩ := s.star.distinct s.core.a.inA.1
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

theorem partners : ({p,q,r} : link) ⊆ anchors F (remark H F b) := by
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

theorem link_subset (he : e ∈ linkDemands H F) : e ⊆ ({p,q,r} : link) := by
  obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp he
  intro t ht
  obtain ⟨ht,hv⟩ := Finset.mem_inter.mp ht
  have htw : t ≠ w := fun h =>
    Finset.disjoint_left.mp (disjoint_verts_del H {w}) (s.residual ▸ hv) (by simp [h])
  have htold : t ∉ I := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (s.isolated h)).1).2 (s.residual ▸ hv)
  rw [s.old] at htold
  rcases s.lost hf with rfl|rfl|rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht htold ⊢ <;> tauto

theorem connected : Connected F := by
  have hp := mem_verts_of_mem s.survives (by simp : p ∈ ({p,q,r} : link))
  let C := compOf F p
  have hC : C ∈ comps F := mem_comps.mpr ⟨p,hp,rfl⟩
  have hpart : ({p,q,r} : link) ∈ C :=
    (isClosedIn_of_mem_comps hC).2 _ s.survives
      (Finset.not_disjoint_iff.mpr ⟨p,by simp,mem_verts_compOf hp⟩)
  apply connected_of_ncomp s.allowed.inA
  rw [ncomp_eq_card_comps]
  apply le_antisymm _ (Finset.card_pos.mpr ⟨C,hC⟩)
  rw [Finset.card_le_one]
  have hsub : comps F ⊆ {C} := by
    intro D hD
    obtain ⟨e,he,hD'⟩ := Finset.mem_biUnion.mp
      (connected_meeting_links s.core.c s.strict hD)
    exact meeting_single_component hC (Finset.Subset.trans (s.link_subset he)
      (edge_subset_verts hpart)) hD'
  intro D hD E hE
  exact (Finset.mem_singleton.mp (hsub hD)).trans (Finset.mem_singleton.mp (hsub hE)).symm

theorem count : weight F (remark H F b) ≤ 3 := by
  have hw := weight_del_le s.core.a.inA (Finset.singleton_subset_iff.mpr s.center) 0
  have hzero : weight H 0 = 0 := by simp [weight]
  rw [hzero, Finset.sum_singleton, Pi.zero_apply, Nat.zero_add, single_loss_eq,
    s.star.deg_eq, ← s.residual,weight_remark] at hw
  have hi := s.card3.ge.trans (Finset.card_le_card s.isolated)
  rw [weight_remark,s.no_old]
  omega

theorem removed : insert w I ⊆ verts H \ verts F := by
  rw [s.residual]
  have hs := removed_subset (Finset.singleton_subset_iff.mpr s.center)
  exact Finset.insert_subset_iff.mpr ⟨hs (Finset.mem_singleton_self _),
    fun _ h => (Finset.mem_sdiff.mp (s.isolated h)).1⟩

theorem degree : deg H w = 3 := s.star.deg_eq

theorem card4 : (insert w I).card = 4 := by
  have h : w ∉ I := fun hw => by have := s.leaves _ hw; have := s.degree; omega
  rw [Finset.card_insert_of_notMem h,s.card3]

theorem narrow : Narrow H (insert w I) 1 := by
  have h : ∀ t ∈ insert w I, Share H t w := by
    intro t ht
    rw [s.old] at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact Share.self s.center
    · exact ⟨_,s.star.mem₁,by simp,by simp⟩
    · exact ⟨_,s.star.mem₂,by simp,by simp⟩
    · exact ⟨_,s.star.mem₃,by simp,by simp⟩
  exact .one (fun a ha b hb => ⟨w,h a ha,h b hb⟩)

theorem size : H.card = F.card + 3 := by
  rw [s.residual]
  exact (card_eq_card_del_add_deg H w).trans (congrArg _ s.degree)

theorem bound (he : Prior M) (hm : H.card ≤ M) (h : cost H b ≤ 567) :
    cost F (remark H F b) ≤ 128 ∧ tau H = tau F + 1 ∧ (verts H).card = (verts F).card + 4 := by
  have h0 := he.nonneg s.allowed s.enough ((Finset.card_lt_card s.strict).trans_le hm)
  have ht := (tau_del_bounds s.core.a.inA {w}).2
  rw [Finset.card_singleton,← s.residual] at ht
  have := s.narrow.any_loss s.strict.1
  have := s.count
  have := s.core.w
  have := s.size
  have := s.card4
  have := Finset.card_sdiff_add_card_eq_card s.removed
  have := Finset.card_sdiff_add_card_eq_card (verts_mono s.strict.1)
  unfold cost at *
  omega

theorem marked : ∀ x ∈ verts F, 0 < remark H F b x → x ∈ ({p,q,r}:link) := by
  intro t ht hm
  rw [remark_apply ht] at hm
  have nn : b t = 0 := by
    have := Finset.single_le_sum (s:=verts F) (f:=b) (fun _ _ => Nat.zero_le _) ht
    have hh := s.no_old
    unfold weight at hh
    omega
  obtain ⟨e,he,ht'⟩ := in_verts_iff.mp (mem_verts_of_deg_pos (show 0 < deg (H \ F) t by omega))
  exact s.link_subset (linkDemands_mem.mpr ⟨e,he,rfl⟩) (Finset.mem_inter.mpr ⟨ht',ht⟩)

theorem incomp (hd : tau H = tau F + 1) {a c t : ℝ} (ht : t ∈ I)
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
  exact s.core.cold t ht ⟨insert t T,⟨htr,by omega⟩,Finset.mem_insert_self _ _⟩

theorem result (l : Light M N) (he : Prior M) (hm : H.card < M) (hn : H.card < N)
    (h : cost H b ≤ 567) : Vector H 7 4 2 := by
  obtain ⟨hu,hd,hv⟩ := s.bound he hm.le h
  have := s.size
  have ipq : Incomp F p q := by
    apply s.incomp hd (show z ∈ I by rw [s.old]; simp)
    intro e he'
    rcases s.lost he' with rfl | rfl | rfl <;> simp
  have ipr : Incomp F p r := by
    apply s.incomp hd (show y ∈ I by rw [s.old]; simp)
    intro e he'
    rcases s.lost he' with rfl | rfl | rfl <;> simp
  have iqr : Incomp F q r := by
    apply s.incomp hd (show x ∈ I by rw [s.old]; simp)
    intro e he'
    rcases s.lost he' with rfl | rfl | rfl <;> simp
  have lm : LowMarks H b := fun x _ hx => s.core.low x (s.core.pos x hx)
  have low := lm.remarkable s.core.a s.strict.1
  obtain ⟨hp,bp⟩ := mem_anchors.mp (s.partners (by simp : p ∈ ({p,q,r}:link)))
  obtain ⟨hq,bq⟩ := mem_anchors.mp (s.partners (by simp : q ∈ ({p,q,r}:link)))
  obtain ⟨hr,br⟩ := mem_anchors.mp (s.partners (by simp : r ∈ ({p,q,r}:link)))
  have cf : CutFree F := by
    apply l.hub he s.allowed s.connected s.enough low (by omega) (by omega)
      (.inl (by omega)) hp bp
    intro t ht bt ne
    have ht' := s.marked _ ht bt
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl|rfl|rfl
    · contradiction
    · exact ipq
    · exact ipr
  obtain ⟨pq,pr,qr⟩ := triple_ne s.allowed.inA.1 s.survives
  have hv' : val F ≤ 83 := by
    have := marks_three hp hq hr bp bq br pq pr qr
    rw [cost_eq] at hu
    omega
  have hc := l.incomp_three he s.allowed cf (by omega) (by omega) hv' hp hq hr
    (low _ hp bp) (low _ hq bq) (low _ hr br) ipq ipr iqr
  have eq := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr s.survives)
    (by rw [hc,Finset.card_singleton])).symm
  have he3 := s.allowed.inA.1.card3 _ s.survives
  rw [eq,tau_singleton he3] at hd
  rw [eq,verts_singleton,he3] at hv
  exact ⟨by omega,by omega,by omega⟩

end OldStar

theorem Shed.star_case {K R : sys} {I e : link} {d : ℝ → ℕ} {M N : ℕ}
    (s : Shed K R e I d) (l : Light M N) (he : Prior M) (hm : K.card ≤ M) (hn : K.card ≤ N)
    (h : val K ≤ 52) (h3 : I.card = 3) (hf : ¬ F7Free (insert I R))
    (leaves : ∀ x ∈ I, deg R x = 1) : Vector K 10 7 4 := by
  obtain ⟨w,x,p,y,q,z,r,star,eq,old⟩ := inserted_side s.a leaves hf
  have st : OldStar R (del R {w}) I d w x p y q z r :=
    ⟨s.toColdSet,leaves,star,eq,old,rfl,h3⟩
  have := s.size
  have := s.bill
  obtain ⟨a,b,c⟩ := st.result l he (by omega) (by omega) (by omega)
  have := s.drop
  have := s.vertices
  exact ⟨by omega,by omega,by omega⟩

#print axioms Shed.star_case
end PA757.Review.Psi
