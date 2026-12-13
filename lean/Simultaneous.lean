import Q8
/- Order 67. Independent high-point deletion, partial restoration and the
   exact positive component. Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths

namespace PA757.Review
variable {α : Type*} [DecidableEq α]
variable {H : System α} {I J : Finset α}

noncomputable def slack (H : System α) : ℤ :=
  3 * ((verts H).card : ℤ) + 2 * H.card - 11 * tau H

def HighSet (H : System α) (I : Finset α) : Prop :=
  (∀ x ∈ I, deg H x = 4) ∧
  ∀ e ∈ H, ∀ x ∈ I, x ∈ e → ∀ y ∈ I, y ∈ e → x = y

def FullHigh (H : System α) (I : Finset α) : Prop :=
  HighSet H I ∧ ∀ x ∈ verts H, x ∉ I → ¬ HighSet H (insert x I)

theorem HighSet.sub (h : HighSet H I) (s : J ⊆ I) : HighSet H J :=
  ⟨fun x hx => h.1 x (s hx), fun e he x hx hxe y hy hye =>
    h.2 e he x (s hx) hxe y (s hy) hye⟩

theorem HighSet.subset (h : HighSet H I) : I ⊆ verts H := by
  intro x hx
  exact mem_verts_of_deg_pos (show 0 < deg H x by rw [h.1 x hx]; omega)

theorem full_exists (H : System α) : ∃ I, FullHigh H I := by
  classical
  let S := (verts H).powerset.filter (HighSet H)
  have he : (∅ : Finset α) ∈ S := by simp [S, HighSet]
  obtain ⟨I,hI,hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅,he⟩
  refine ⟨I,(Finset.mem_filter.mp hI).2,?_⟩
  intro x _ hx hxI
  have hs : insert x I ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hxI.subset,hxI⟩
  have hle := hmax _ hs
  rw [Finset.card_insert_of_notMem hx] at hle
  omega

theorem high_count (h : HighSet H I) :
    (del H I).card + 4 * I.card = H.card := by
  induction I using Finset.induction_on with
  | empty => simp [del]
  | @insert x J hx ih =>
    have hJ : HighSet H J := h.sub (Finset.subset_insert _ _)
    have hd : del H (insert x J) = del (del H J) {x} := by
      ext e
      simp [del,Finset.disjoint_insert_right,and_assoc,and_comm,and_left_comm]
    have heq : (del H J).filter (x ∈ ·) = H.filter (x ∈ ·) := by
      ext e
      simp only [del,Finset.mem_filter]
      refine ⟨fun h' => ⟨h'.1.1,h'.2⟩,?_⟩
      rintro ⟨he,hxe⟩
      refine ⟨⟨he,Finset.disjoint_left.mpr ?_⟩,hxe⟩
      intro y hye hy
      have eq := h.2 e he x (Finset.mem_insert_self _ _) hxe y
        (Finset.mem_insert_of_mem hy) hye
      exact hx (eq.symm ▸ hy)
    have hh : deg (del H J) x = 4 := by
      rw [deg,heq]
      exact h.1 x (Finset.mem_insert_self _ _)
    have := card_eq_card_del_add_deg (del H J) x
    have prev := ih hJ
    rw [hd,Finset.card_insert_of_notMem hx]
    omega

theorem full_subcubic (hc : ∀ x ∈ verts H, deg H x ≤ 4)
    (h : FullHigh H I) : Subcubic (del H I) := by
  intro x
  by_contra! hgt
  have hxD := mem_verts_of_deg_pos (show 0 < deg (del H I) x by omega)
  have hx := verts_mono (del_subset H I) hxD
  have hxI : x ∉ I := fun h' => Finset.disjoint_left.mp (disjoint_verts_del H I) hxD h'
  have hle := hc x hx
  have hge := deg_mono (del_subset H I) x
  have heq : (del H I).filter (x ∈ ·) = H.filter (x ∈ ·) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact Finset.mem_filter.mpr ⟨del_subset _ _ (Finset.mem_filter.mp he).1,
        (Finset.mem_filter.mp he).2⟩
    · change deg H x ≤ deg (del H I) x
      omega
  have hd : ∀ e ∈ H, x ∈ e → Disjoint e I := by
    intro e he hxe
    have h' : e ∈ (del H I).filter (x ∈ ·) := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨he,hxe⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).2
  apply h.2 x hx hxI
  constructor
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h'
    · omega
    · exact h.1.1 y h'
  · intro e he a ha hae b hb hbe
    rcases Finset.mem_insert.mp ha with rfl|hleft <;>
      rcases Finset.mem_insert.mp hb with rfl|hright
    · rfl
    · exact False.elim (Finset.disjoint_left.mp (hd e he hae) hbe hright)
    · exact False.elim (Finset.disjoint_left.mp (hd e he hbe) hae hleft)
    · exact h.1.2 e he a hleft hae b hright hbe

theorem add_slack (ha : InA H) : ∑ C ∈ comps H, slack C = slack H := by
  have h1 := sum_card_verts_comps ha.edges_nonempty
  have h2 := sum_card_comps ha.edges_nonempty
  have h3 := tau_eq_sum_comps ha.edges_nonempty
  unfold slack
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    ← Nat.cast_sum,h1,h2,← h3]

variable [Infinite α]

theorem slack_nonneg (ha : InA H) (hs : Sparse H) : 0 ≤ slack H := by
  have := sparse_inequality ha hs
  unfold slack
  omega

theorem one_component (ha : InA H) (hs : Sparse H) (hb : slack H = 1) :
    ∃ P ∈ comps H, slack P = 1 ∧ ∀ Q ∈ comps H, Q ≠ P → slack Q = 0 := by
  have nc : ∀ C ∈ comps H, 0 ≤ slack C := by
    intro C hc
    have sub := (isClosedIn_of_mem_comps hc).1
    exact slack_nonneg (ha.mono sub) (sparse_subset hs sub)
  have hh : ∑ C ∈ comps H, slack C = 1 := (add_slack ha).trans hb
  have hex : ∃ C ∈ comps H, slack C ≠ 0 := by
    by_contra! bad
    have hz := Finset.sum_eq_zero bad
    omega
  obtain ⟨P,hp,hne⟩ := hex
  have hp0 := nc P hp
  have h1 := Finset.single_le_sum nc hp
  have h2 := Finset.sum_erase_add (comps H) slack hp
  have hz : ∑ C ∈ (comps H).erase P, slack C = 0 := by omega
  refine ⟨P,hp,by omega,?_⟩
  intro Q hq hne'
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun C hc =>
    nc C (Finset.mem_of_mem_erase hc))).mp hz Q (Finset.mem_erase.mpr ⟨hne',hq⟩)

theorem deletion (ha : InA H) (hs : Sparse H) (hb : slack H ≤ 1)
    (hi : HighSet H I) :
    (verts (del H I)).card + I.card = (verts H).card ∧
    (del H I).card + 4 * I.card = H.card ∧
    tau (del H I) + I.card = tau H ∧
    slack (del H I) = slack H ∧
    (isolates H I) = ∅ := by
  have hc := high_count hi
  have hV := card_verts_eq_del hi.subset
  have hT := (tau_del_bounds ha I).2
  have nn := slack_nonneg (ha.mono (del_subset H I)) (sparse_subset hs (del_subset H I))
  unfold slack at hb nn ⊢
  refine ⟨by omega,hc,by omega,by omega,Finset.card_eq_zero.mp ?_⟩
  omega

theorem simultaneous67 {F : Finset ℝ} (h : Critical67 F) :
    ∃ I, FullHigh (apEdges F) I ∧ Subcubic (del (apEdges F) I) ∧
    ∀ J ⊆ I,
      J.card ≤ 16 ∧ (del (apEdges F) J).Nonempty ∧
      (verts (del (apEdges F) J)).card + J.card = 67 ∧
      (del (apEdges F) J).card + 4 * J.card = 65 ∧
      tau (del (apEdges F) J) + J.card = 30 ∧
      slack (del (apEdges F) J) = 1 ∧
      isolates (apEdges F) J = ∅ ∧
      ∃ P ∈ comps (del (apEdges F) J), slack P = 1 ∧
        ∀ Q ∈ comps (del (apEdges F) J), Q ≠ P → slack Q = 0 := by
  obtain ⟨h45,hN,hV,_,hM,hT,dg,_⟩ := h
  have ha := apEdges_inA h45
  have hs := apEdges_sparse h45
  have hb : slack (apEdges F) = 1 := by
    unfold slack
    rw [hV,hN,hM,hT]
    norm_num
  have cap : ∀ x ∈ verts (apEdges F), deg (apEdges F) x ≤ 4 := by
    rw [hV]
    exact fun x hx => (dg x hx).1
  obtain ⟨I,hI⟩ := full_exists (apEdges F)
  refine ⟨I,hI,full_subcubic cap hI,?_⟩
  intro J hJ
  obtain ⟨v,m,t,b,s⟩ := deletion ha hs hb.le (hI.1.sub hJ)
  rw [hV,hN] at v
  rw [hM] at m
  rw [hT] at t
  rw [hb] at b
  have sub := del_subset (apEdges F) J
  refine ⟨by omega,Finset.card_pos.mp (by omega),v,m,t,b,s,?_⟩
  exact one_component (ha.mono sub) (sparse_subset hs sub) b

#check @simultaneous67
#print axioms simultaneous67
end PA757.Review
