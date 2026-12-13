import FiveSides
/- Inheritance with one or two crossings. No restriction on repeated positions.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure RowPair (H : sys) : Prop where
  a : Allowed H
  c : CutFree H
  pair : HasPair H
  min : 25 ≤ val H

structure Both (H A B : sys) (b : ℝ → ℕ) : Prop where
  sides : Sides H A B
  left : RowPair A
  right : RowPair B
  price : val A + val B ≤ cost H b - 45

theorem Spans.has (s : Spans A B e) : (∃ x ∈ e, x ∈ verts A) ∧ ∃ x ∈ e, x ∈ verts B := by
  obtain ⟨x,xa,y,yb,rfl⟩ := s
  exact ⟨⟨x,by simp,xa⟩,y,by simp,yb⟩


structure HubAt (H : sys) (b : ℝ → ℕ) (x : ℝ) : Prop where
  hx : x ∈ verts H
  bx : 0 < b x
  ip : ∀ y ∈ verts H, 0 < b y → y ≠ x → Incomp H x y

theorem HubAt.limits (h : HubAt A b x) (he : Prior M) (l : Light M N)
    (a : Allowed H) (s : Sufficient H b) (lm : LowMarks H b) (m : H.card < M)
    (n : H.card < N) (ha : A ∈ comps H) :
    25 ≤ cost A b ∧ (cost A b ≤ 153 → RowPair A) := by
  have aa := a.component ha
  have c := connected_component a.inA ha
  have sp := s.component ha
  have low := lm.piece ha
  have ma := Finset.card_le_card (isClosedIn_of_mem_comps ha).1
  have bx : 0 < restrictMarks A b x := by rw [restrictMarks_apply h.hx]; exact h.bx
  obtain ⟨y,hy,w,hw,ne⟩ := component_two_anchors s ha
  have ex : ∃ y ∈ anchors A b, y ≠ x := by
    by_cases eq : y = x
    · exact ⟨w,hw,by rw [← eq];exact ne.symm⟩
    exact ⟨y,hy,eq⟩
  obtain ⟨y,hy,ne⟩ := ex
  obtain ⟨hy,by'⟩ := mem_anchors.mp hy
  have ip := h.ip _ hy by' ne
  have dy : 0 < restrictMarks A b y := by rwa [restrictMarks_apply hy]
  constructor
  · simpa using l.incomp_cost he aa sp (by omega) (by omega) h.hx hy bx dy ip
  intro v
  have cf := l.hub he aa c sp low (by omega) (by omega) (.inl (by rwa [cost_restrict]))
    h.hx bx (by
      intro y hy by' ne
      rw [restrictMarks_apply hy] at by'
      exact h.ip _ hy by' ne)
  refine ⟨aa,cf,⟨x,h.hx,y,hy,low _ h.hx bx,low _ hy dy,ip⟩,?_⟩
  by_contra! hlow
  exact (l _ aa cf (by omega) (by omega) (by omega)).2 _ h.hx _ hy ip

theorem FiveSides.hubs (r : FiveSides H A B b z e f) (span : Spans A B f) :
    HubAt A b z ∧ ∃ y ∈ f, HubAt B b y := by
  obtain ⟨x,xa,y,yb,eq⟩ := span
  have fy : y ∈ f := by rw [eq];simp
  have ex : ∃ p ∈ e, p ∈ verts B := by
    by_contra! hn
    have sub : e ⊆ verts A := fun p hp => (r.sides.either (r.sub hp)).resolve_right (hn p hp)
    have cnt := r.count r.sides.sub
    rw [Finset.inter_eq_right.mpr sub,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr r.za),
      r.he,Finset.card_singleton] at cnt
    have := weight_ge r.s r.sides.hb
    have h := r.sides.w b
    rw [r.w] at h
    have := Finset.card_pos.mpr (show (verts A ∩ f).Nonempty from
      ⟨x,Finset.mem_inter.mpr ⟨xa,by rw [eq];simp⟩⟩)
    omega
  obtain ⟨p,hp,pb⟩ := ex
  refine ⟨⟨r.za,r.pos,?_⟩,y,fy,yb,r.swap.mark fy,?_⟩
  · intro w hw bw ne
    rcases (r.active (verts_mono r.sides.sub hw)).mp bw with h|h|h
    · contradiction
    · exact r.onA h fy yb
    · exact r.swap.onA h hp pb
  intro w hw bw ne
  have notin : w ∉ verts A := Finset.disjoint_right.mp r.sides.dis hw
  rcases (r.active (verts_mono r.sides.rev.sub hw)).mp bw with h|h|h
  · exact (notin (h.symm ▸ r.za)).elim
  · exact (r.onB h fy).symm
  rw [eq] at h
  rcases Finset.mem_insert.mp h with h|h
  · exact (notin (h.symm ▸ xa)).elim
  exact (ne (Finset.mem_singleton.mp h)).elim

theorem FiveSides.both (r : FiveSides H A B b z e f) (he : Prior M) (l : Light M N)
    (m : H.card < M) (n : H.card < N) (v : cost H b ≤ 172) (span : Spans A B f) :
    Both H A B b := by
  obtain ⟨ha,y,_,hb⟩ := r.hubs span
  obtain ⟨pa,aa⟩ := ha.limits he l r.a r.s r.lm m n r.sides.ha
  obtain ⟨pb,bb⟩ := hb.limits he l r.a r.s r.lm m n r.sides.hb
  have price := r.sides.price b
  refine ⟨r.sides,aa (by omega),bb (by omega),?_⟩
  have w := r.sides.w b
  have := r.w
  rw [cost_eq A b,cost_eq B b] at price
  omega

theorem FiveReq.low (r : FiveReq H b z e f) (he : Prior M) (l : Light M N)
    (m : H.card + 2 < M) (n : H.card + 2 < N) (v : cost H b ≤ 128) :
    ∃ A B, FiveSides H A B b z e f ∧ Spans A B e ∧ Spans A B f ∧ Both H A B b := by
  obtain ⟨A,B,h⟩ := r.parts he (by omega) (by omega) (r.not_connected l he m n (by omega))
  have g := h.swap.spans l he m n v
  exact ⟨A,B,h,h.spans l he m n v,g,h.both he l (by omega) (by omega) (by omega) g⟩

#print axioms FiveReq.low
#print axioms FiveSides.both
end PA757.Review.Psi
