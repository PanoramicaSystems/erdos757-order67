import SeenAll
/- Two unavailable low marks. The 379/424 bounds and the unique
   two-mark component at a cost of at most 423. Local §4.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C A B : sys} {b : ℝ → ℕ} {e f X T : link} {x y z p q : ℝ} {M j k : ℕ}

theorem Light.bad_connected (l : Light M j) (he : Prior M) (a : Allowed H) (c : Connected H)
    (s : Sufficient H b) (lm : LowMarks H b) (m : H.card + 2 < M) (n : H.card + 2 ≤ j)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y) (bx : 0 < b x) (by' : 0 < b y)
    (ux : ¬ Available H x) (uy : ¬ Available H y) :
    379 ≤ cost H b ∧ (3 ≤ weight H b → 424 ≤ cost H b) := by
  by_contra bad
  let G := del H {x}
  let P := linkDemands H G
  let d := remark H G b
  have hx' := one_le_deg hx
  have dx := lm _ hx bx
  have hf : G ⊂ H := del_strict hx
  have hsize := Finset.card_lt_card hf
  have ag := a.mono hf.1
  have sg : Sufficient G d := s.remark hf.1
  have lg : LowMarks G d := lm.remarkable a hf.1
  have nn := he.nonneg ag sg (by omega)
  have price : cost G d ≤ cost H b - 160 - 205*(isolates H {x}).card -
      45*((b x : ℤ) + deg H x) := cost_bad a.inA hx ux b
  have iso : (isolates H {x}).card = 0 := by omega
  have hy' : y ∈ verts G := survives_delete hy ne iso
  have count : weight G d + b x = weight H b + 2*deg H x := weight_del_exact a.inA hx b iso
  have cnt : P.card ≤ deg H x := link_count_le H x
  have pairs : ∀ e ∈ P, e.card = 2 := fun _ h => single_links_are_pairs a.inA hx iso h
  have u : UsesMarks G d (insert {y} P) :=
    link_extra_marks H (Finset.singleton_subset_iff.mpr hy') (by simpa using by')
  have hc : comps G ⊆ touched G P := connected_meeting_links c hf
  have no : ¬ CanMeet G (insert {y} P) :=
    no_lift_unavailable (tau_del_of_forced a.inA.edges_nonempty
      (fun T hT hxT => ux ⟨T,hT,hxT⟩)) (by simpa using uy)
  apply no
  by_cases h1 : deg H x = 1
  · have cy : compOf G y ∈ comps G := mem_comps.mpr ⟨y,hy',rfl⟩
    obtain ⟨e,he',_⟩ := touch_iff.mp (hc cy)
    have hP : P = {e} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he')
      (by rw [Finset.card_singleton]; omega)).symm
    rw [hP] at u hc ⊢
    rw [touched,Finset.singleton_biUnion] at hc
    exact l.with_pair he ag sg lg (by omega) (by omega) u (pairs e he')
      (fun _ hp _ hq => linkDemands_nonadj a.inA hf.1 he' hp hq) hc (by omega)
  have pl := single_plus_pairs y pairs
  have sm : ∀ e ∈ insert {y} P, e.card ≤ 2 := by
    intro e h
    rcases Finset.mem_insert.mp h with rfl|h
    · simp
    exact (pairs _ h).le
  have fp : FreePairs G (insert {y} P) := by
    intro e h h2
    rcases Finset.mem_insert.mp h with rfl|h
    · simp at h2
    exact fun _ hp _ hq => linkDemands_nonadj a.inA hf.1 h hp hq
  by_cases hh : cost G d ≤ 94
  · exact l.serve he ag sg lg u pl fp sm (by omega) (by omega) (Or.inl hh)
  have hfull : comps G ⊆ touched G (insert {y} P) := by
    intro C hC
    obtain ⟨e,h,hit⟩ := touch_iff.mp (hc hC)
    exact met_from_touch (Finset.mem_insert_of_mem h) hit
  have := Finset.card_insert_le ({y}:link) P
  exact l.seen128 he ag sg lg u pl fp sm (by omega) (by omega) hfull (by omega)
    (by omega) (by omega)

theorem Prior.two_budget (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (m : H.card < M) (hA : A ∈ comps H) (hB : B ∈ comps H) (ne : A ≠ B) :
    cost A b + cost B b ≤ cost H b := by
  have sub := Finset.insert_subset_iff.mpr ⟨hA,Finset.singleton_subset_iff.mpr hB⟩
  have := he.subset a s m sub
  rwa [Finset.sum_pair ne] at this

theorem Prior.bad_comp (he : Prior M) (a : Allowed H) (s : Sufficient H b)
    (m : H.card ≤ M) (hc : C ∈ comps H) (hx : x ∈ verts C)
    (bx : 0 < b x) (ux : ¬ Available H x) : 250 ≤ cost C b := by
  have cl := isClosedIn_of_mem_comps hc
  have hh := avail_cost he (a.component hc) (s.component hc) ((Finset.card_le_card cl.1).trans m)
    hx (fun hv => ux (closed_available_lift a.inA cl hv))
  rw [cost_restrict,restrictMarks_apply hx] at hh
  have := one_le_deg hx
  omega

theorem Light.bad_two (l : Light M j) (he : Prior M) (a : Allowed H)
    (s : Sufficient H b) (lm : LowMarks H b) (m : H.card + 2 < M) (n : H.card + 2 ≤ j)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (ne : x ≠ y) (bx : 0 < b x) (by' : 0 < b y)
    (ux : ¬ Available H x) (uy : ¬ Available H y) :
    379 ≤ cost H b ∧ (cost H b ≤ 423 →
      ∃ C ∈ comps H, x ∈ verts C ∧ y ∈ verts C ∧ weight C b = 2 ∧ 379 ≤ cost C b) := by
  have ax : compOf H x ∈ comps H := mem_comps.mpr ⟨x,hx,rfl⟩
  have ay : compOf H y ∈ comps H := mem_comps.mpr ⟨y,hy,rfl⟩
  have vx := mem_verts_compOf hx
  have vy := mem_verts_compOf hy
  by_cases eq : compOf H x = compOf H y
  · rw [← eq] at vy
    have cl := isClosedIn_of_mem_comps ax
    have := Finset.card_le_card cl.1
    have h := l.bad_connected he (a.component ax) (connected_component a.inA ax)
      (s.component ax) (lm.piece ax) (by omega) (by omega) vx vy ne
      (by rw [restrictMarks_apply vx]; exact bx) (by rw [restrictMarks_apply vy]; exact by')
      (fun v => ux (closed_available_lift a.inA cl v)) (fun v => uy (closed_available_lift a.inA cl v))
    rw [cost_restrict,weight_restrictMarks] at h
    have := he.budget a s (by omega) ax
    have := weight_ge s ax
    exact ⟨by omega,fun _ => ⟨_,ax,vx,vy,by omega,h.1⟩⟩
  have := he.bad_comp a s (by omega) ax vx bx ux
  have := he.bad_comp a s (by omega) ay vy by' uy
  have := he.two_budget a s (by omega) ax ay eq
  exact ⟨by omega,fun _ => by omega⟩

#print axioms Light.bad_two
end PA757.Review.Psi
