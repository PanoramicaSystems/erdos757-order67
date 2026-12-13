import HomeCost
/- The joint prescription with a single joining triple.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F D W C A B : sys} {b : ℝ → ℕ} {e f X T : link} {x y z p q : ℝ} {M j k : ℕ}

theorem Works.of_meet (a : InA F) (sub : verts D ⊆ verts F) (ok : CanMeet F D) : Works F D := by
  obtain ⟨T,ht,hd⟩ := ok
  let g := fun C => D.filter (fun e => (e ∩ (T ∩ verts C)).Nonempty)
  refine ⟨g,?_,?_⟩
  · intro C hc
    exact ⟨_,(Cycles.closed_restrict a (isClosedIn_of_mem_comps hc) ht).1,
      fun _ he => (Finset.mem_filter.mp he).2⟩
  intro e he
  obtain ⟨z,hz⟩ := hd _ he
  obtain ⟨ze,zt⟩ := Finset.mem_inter.mp hz
  have zv := sub (mem_verts_of_mem he ze)
  have zc := mem_verts_compOf zv
  exact ⟨_,meeting_of_mem (mem_comps.mpr ⟨z,zv,rfl⟩) ze zc,
    Finset.mem_filter.mpr ⟨he,z,Finset.mem_inter.mpr ⟨ze,Finset.mem_inter.mpr ⟨zt,zc⟩⟩⟩⟩

theorem weaken (h : CanMeet H D) (hw : W ⊆ D) : CanMeet H W := by
  obtain ⟨T,hT,h⟩ := h
  exact ⟨T,hT,fun _ he => h _ (hw he)⟩

theorem piece_meet (a : InA F) (hc : C ∈ comps F) (h : CanMeet C D) : CanMeet F D := by
  apply Works.meet _ a
  apply Works.single a _ h
  obtain ⟨T,ht,hd⟩ := h
  intro e he
  obtain ⟨x,hx⟩ := hd e he
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  exact meeting_of_mem hc hxe (minimum_support ht hxt)

theorem meet_one (av : Available H x) (hx : x ∈ e) : CanMeet H {e} := by
  obtain ⟨T,ht,hxt⟩ := av
  refine ⟨T,ht,?_⟩
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  exact ⟨x,Finset.mem_inter.mpr ⟨hx,hxt⟩⟩

theorem Pieces.one (g : Pieces F b) (hc : C ∈ meetingPieces F e) : CanMeet C {e} := by
  obtain ⟨x,hxe,hx⟩ := met_point hc
  exact meet_one (g.av C (mem_meetingPieces.mp hc).1 x hx) hxe

theorem Light.joint (l : Light M j) (a : Allowed H) (c : CutFree H)
    (av : Available H z) (hz : z ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dz : deg H z ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (hpq : p ≠ q) (na : ¬ (adjGraph H).Adj p q) (hz' : z ∈ e) (hp' : p ∈ f) (hq' : q ∈ f)
    (m : H.card + 2 ≤ M) (n : H.card + 2 < j) (v : val H ≤ 83) : CanMeet H {e,f} := by
  by_contra bad
  have ip : Incomp H z p := by by_contra h; exact bad (pair_meet hz' hp' h)
  have iq : Incomp H z q := by by_contra h; exact bad (pair_meet hz' hq' h)
  exact l.simple a c m n v ⟨hz,hp,hq,dz,dp,dq,av.ne_of_incomp ip,av.ne_of_incomp iq,hpq,na,ip,iq⟩

theorem join_nonadj (a : InA H) (sp : Splits H b F) (he : e ∈ H \ F)
    (hc : C ∈ comps F) (hp : p ∈ e) (hq : q ∈ e) : ¬ (adjGraph C).Adj p q := by
  intro h
  obtain ⟨hn,f,hf,hpf,hqf⟩ := adj_iff_incident.mp h
  have hh := (isClosedIn_of_mem_comps hc).1 hf
  have eq := eq_of_two_common a.1 (Finset.mem_sdiff.mp he).1 (sp.sub hh) hn hp hq hpf hqf
  exact (Finset.mem_sdiff.mp he).2 (eq.symm ▸ hh)

theorem Light.major (l : Light M j) (a : Allowed H) (sp : Splits H b F)
    (g : Pieces F (remark H F b)) (m : H.card ≤ M) (n : H.card < j)
    (he : e ∈ H \ F) (hc : C ∈ comps F) (hz : z ∈ verts C) (dz : deg H z ≤ 2)
    (v : val C ≤ 83) (h2 : 2 ≤ (e ∩ verts C).card) : CanMeet C {{z},e} := by
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp h2
  have dp := (sp.join_meets_mark a he hc hp).2
  have dq := (sp.join_meets_mark a he hc hq).2
  obtain ⟨hp,hp'⟩ := Finset.mem_inter.mp hp
  obtain ⟨hq,hq'⟩ := Finset.mem_inter.mp hq
  have dz' := (deg_mono ((isClosedIn_of_mem_comps hc).1.trans sp.sub) z).trans dz
  have := sp.join_card_margin he hc
  exact l.joint (g.a.component hc) (sp.free C hc) (g.av C hc _ hz) hz hp' hq' dz' dp dq hpq
    (join_nonadj a.inA sp he hc hp hq) (Finset.mem_singleton_self z) hp hq (by omega) (by omega) v

theorem home_both (g : Pieces F b) (hx : x ∈ verts F) (hy : y ∈ verts F)
    (ok : ∀ C ∈ comps F, x ∈ verts C → y ∈ verts C → ¬ Incomp C x y) :
    CanMeet F (singles x y) := by
  have ax : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hx,rfl⟩
  have ay : compOf F y ∈ comps F := mem_comps.mpr ⟨y,hy,rfl⟩
  have vx := mem_verts_compOf hx
  have vy := mem_verts_compOf hy
  by_cases eq : compOf F x = compOf F y
  · rw [← eq] at vy
    exact piece_meet g.a.inA ax (pair_meet (Finset.mem_singleton_self x)
      (Finset.mem_singleton_self y) (ok _ ax vx vy))
  have hu := two_choices g.a.inA ax ay eq (meet_one (g.av _ ax _ vx) (Finset.mem_singleton_self x))
    (meet_one (g.av _ ay _ vy) (Finset.mem_singleton_self y))
  exact weaken hu (by simp [singles])

theorem Light.home_join (l : Light M j) (a : Allowed H) (sp : Splits H b F)
    (g : Pieces F (remark H F b)) (m : H.card ≤ M) (n : H.card < j)
    (he : e ∈ H \ F) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2)
    (ok : ∀ C ∈ comps F, x ∈ verts C → y ∈ verts C → ¬ Incomp C x y)
    (two : (touched F (insert e (singles x y))).card = 2)
    (v : ∀ C ∈ touched F (insert e (singles x y)), val C ≤ 83) :
    CanMeet F (insert e (singles x y)) := by
  have hx' : x ∈ verts F := sp.verts_eq.symm ▸ hx
  have hy' : y ∈ verts F := sp.verts_eq.symm ▸ hy
  have ax : compOf F x ∈ comps F := mem_comps.mpr ⟨x,hx',rfl⟩
  have ay : compOf F y ∈ comps F := mem_comps.mpr ⟨y,hy',rfl⟩
  have vx := mem_verts_compOf hx'
  have vy := mem_verts_compOf hy'
  have xe : compOf F x ∈ touched F (insert e (singles x y)) := met_from_touch
    (show ({x}:link) ∈ insert e (singles x y) by simp [singles])
    (meeting_of_mem ax (Finset.mem_singleton_self x) vx)
  have ye : compOf F y ∈ touched F (insert e (singles x y)) := met_from_touch
    (show ({y}:link) ∈ insert e (singles x y) by simp [singles])
    (meeting_of_mem ay (Finset.mem_singleton_self y) vy)
  by_cases eq : compOf F x = compOf F y
  · rw [← eq] at vy
    have good : CanMeet (compOf F x) (singles x y) := pair_meet (Finset.mem_singleton_self x)
      (Finset.mem_singleton_self y) (ok _ ax vx vy)
    have ex : ∃ C ∈ meetingPieces F e, compOf F x ≠ C := by
      by_contra! hn
      apply sp.crosses e he _ ax
      intro z hz
      have zv : z ∈ verts F := sp.verts_eq.symm ▸ mem_verts_of_mem (Finset.mem_sdiff.mp he).1 hz
      have zc := mem_verts_compOf zv
      rw [hn _ (meeting_of_mem (mem_comps.mpr ⟨z,zv,rfl⟩) hz zc)]
      exact zc
    obtain ⟨C,hC,ne⟩ := ex
    have hu := two_choices g.a.inA ax (mem_meetingPieces.mp hC).1 ne good (g.one hC)
    exact weaken hu (by simp)
  have sub : homes F x y ⊆ touched F (insert e (singles x y)) :=
    Finset.insert_subset_iff.mpr ⟨xe,Finset.singleton_subset_iff.mpr ye⟩
  have eq' := Finset.eq_of_subset_of_card_le sub (by rw [two,homes,Finset.card_pair eq])
  have sub' : meetingPieces F e ⊆ homes F x y := fun _ h =>
    eq'.symm ▸ met_from_touch (Finset.mem_insert_self _ _) h
  obtain ⟨_,C,hC,hc,h2⟩ := sp.trapped_major a.inA hx hy he sub'
  simp only [homes,Finset.mem_insert,Finset.mem_singleton] at hC
  rcases hC with rfl|rfl
  · have hu := two_choices g.a.inA ax ay eq (l.major a sp g m n he ax vx dx (v _ xe) h2)
      (meet_one (g.av _ ay _ vy) (Finset.mem_singleton_self y))
    exact weaken hu (by simp [Finset.insert_subset_iff,singles])
  · have hu := two_choices g.a.inA ay ax (Ne.symm eq) (l.major a sp g m n he ay vy dy (v _ ye) h2)
      (meet_one (g.av _ ax _ vx) (Finset.mem_singleton_self x))
    exact weaken hu (by simp [Finset.insert_subset_iff,singles])

#print axioms Light.home_join
end PA757.Review.Psi
