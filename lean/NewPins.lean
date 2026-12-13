import Triangle
/- Reducing marks to two after an insertion. There is at most one
   unusable choice of a new marked point on the triple.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {G H F A B : sys} {b : ℝ → ℕ} {e f I : link} {x y z p q r : ℝ} {M j : ℕ}

def Remote (G : sys) (e : link) (r x : ℝ) := ∃ A ⊆ G, e ∈ A ∧ r ∉ verts A ∧
    ∀ z ∈ verts A, z ∈ verts (G \ A) → z = x

theorem remote_unique (c : Connected G) (hr : r ∈ verts G)
    (hx : x ∈ e) (hy : y ∈ e) (a : Remote G e r x) (b : Remote G e r y) : x = y := by
  obtain ⟨A,ha,ea,ra,u⟩ := a
  obtain ⟨B,hb,eb,rb,v⟩ := b
  by_contra ne
  have cl : IsClosedIn G (A ∪ B) := by
    refine ⟨Finset.union_subset ha hb,?_⟩
    intro f hf hit
    obtain ⟨z,hzf,hz⟩ := Finset.not_disjoint_iff.mp hit
    rw [verts_union] at hz
    by_contra hn
    have za := mem_verts_of_mem (Finset.mem_sdiff.mpr
      ⟨hf,fun h => hn (Finset.mem_union_left _ h)⟩ : f ∈ G \ A) hzf
    have zb := mem_verts_of_mem (Finset.mem_sdiff.mpr
      ⟨hf,fun h => hn (Finset.mem_union_right _ h)⟩ : f ∈ G \ B) hzf
    rcases Finset.mem_union.mp hz with h|h
    · have eq := u _ h za
      exact ne (v _ (mem_verts_of_mem eb hx) (eq ▸ zb))
    have eq := v _ h zb
    exact ne (u _ (mem_verts_of_mem ea hy) (eq ▸ za)).symm
  have eq := c.eq_of_closed cl ⟨e,Finset.mem_union_left _ ea⟩
  rw [← eq,verts_union] at hr
  exact (Finset.mem_union.mp hr).elim ra rb

theorem insert_pins (s : Sufficient H b) (hi : I ⊆ verts (insert e H))
    (sub : ∀ x, 0 < b x → x ∈ e ∨ x ∈ I)
    (en : ∀ A ⊆ insert e H, e ∈ A → ∃ u ∈ verts A, u ∈ I ∧
      ∃ v ∈ verts A, (v ∈ I ∨ v ∈ verts (insert e H \ A)) ∧ u ≠ v) :
    Sufficient (insert e H) (pins I) := by
  refine ⟨fun x hx => pins_zero.mpr (fun h => hx (hi h)),?_⟩
  intro A hA hn
  by_cases he : e ∈ A
  · obtain ⟨u,hu,ui,v,hv,vi,ne⟩ := en A hA he
    exact Finset.one_lt_card.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,.inl (pins_pos.mpr ui)⟩,
      v,Finset.mem_filter.mpr ⟨hv,vi.imp_left pins_pos.mpr⟩,ne⟩
  have hsub : A ⊆ H := fun _ h =>
    (Finset.mem_insert.mp (hA h)).resolve_left (fun eq => he (eq ▸ h))
  apply (s.2 _ hsub hn).trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hxa,v⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxa,?_⟩
  rcases v with h|h
  · rcases sub x h with hv|hv
    · exact .inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,he⟩) hv)
    exact .inl (pins_pos.mpr hv)
  exact .inr (verts_mono (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (Finset.Subset.refl _)) h)

theorem side_pins (s : Sufficient H b) (hx : x ∈ e) (hy : y ∈ e) (ne : x ≠ y)
    (sub : ∀ z, 0 < b z → z ∈ e) :
    Sufficient (insert e H) (pins {x,y}) := by
  apply insert_pins s (pair_subset (mem_verts_of_mem (Finset.mem_insert_self _ _) hx)
    (mem_verts_of_mem (Finset.mem_insert_self _ _) hy)) (fun z hz => .inl (sub z hz))
  exact fun A _ he => ⟨x,mem_verts_of_mem he hx,by simp,y,mem_verts_of_mem he hy,.inl (by simp),ne⟩

theorem outer_pins (s : Sufficient H b) (c : Connected (insert e H)) (hr : r ∈ verts H)
    (nr : r ∉ e) (h2 : 2 ≤ e.card) (sub : ∀ z, 0 < b z → z ∈ e ∨ z = r) :
    ∃ x ∈ e, Sufficient (insert e H) (pins {x,r}) := by
  have hr' := verts_mono (Finset.subset_insert e H) hr
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp h2
  have ex : ∃ x ∈ e, ¬ Remote (insert e H) e r x := by
    by_contra! h
    exact pq (remote_unique c hr' hp hq (h p hp) (h q hq))
  obtain ⟨x,hx,h⟩ := ex
  refine ⟨x,hx,?_⟩
  apply insert_pins s (pair_subset (mem_verts_of_mem (Finset.mem_insert_self _ _) hx) hr')
    (fun z hz => (sub z hz).imp_right (fun eq => by simp [eq]))
  intro A ha he
  refine ⟨x,mem_verts_of_mem he hx,by simp,?_⟩
  by_cases hv : r ∈ verts A
  · exact ⟨r,hv,.inl (by simp),fun eq => nr (eq ▸ hx)⟩
  by_contra! bad
  exact h ⟨A,ha,he,hv,fun z hz hv => (bad z hz (.inr hv)).symm⟩

theorem insert_cold (a : InA (insert e H)) (cold : ∀ x ∈ e, ¬ Available H x) :
    tau H + 1 ≤ tau (insert e H) := by
  obtain ⟨T,ht,-⟩ := exists_tauSet a.edges_nonempty
  have htH : IsTransversal H T := fun f hf => ht.1 f (Finset.mem_insert_of_mem hf)
  have hT := tau_le_card htH
  obtain ⟨x,hx⟩ := ht.1 _ (Finset.mem_insert_self _ _)
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  by_contra! hn
  exact cold x hxe ⟨T,⟨htH,le_antisymm (ht.2.trans_le (by omega)) hT⟩,hxt⟩

theorem insert_cold_cost (a : InA (insert e H)) (sub : e ⊆ verts H)
    (cold : ∀ x ∈ e, ¬ Available H x) (ne : e ∉ H) (b : ℝ → ℕ) (hw : 4 ≤ weight H b)
    (x y : ℝ) : cost (insert e H) (pins {x,y}) ≤ cost H b - 606 := by
  have hv : verts (insert e H) = verts H := by rw [verts_insert,Finset.union_eq_right.mpr sub]
  have h3 := a.1.card3 e (Finset.mem_insert_self _ _)
  have hh := J_insert H e
  have := insert_cold a cold
  have hw' : weight (insert e H) (pins {x,y}) ≤ 2 := by
    rw [pins_card]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by
      simpa using Finset.card_insert_le x ({y}:link))
  unfold cost
  rw [hv,Finset.card_insert_of_notMem ne]
  omega

#print axioms outer_pins
#print axioms insert_cold_cost
end PA757.Review.Psi
