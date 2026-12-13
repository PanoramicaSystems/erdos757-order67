import Trio
/- One side when three demands cross, and its threshold.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

def TriangleMarks (H : sys) (b : ℝ → ℕ) :=
  ∃ x ∈ anchors H b, ∃ y ∈ anchors H b, ∃ z ∈ anchors H b, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    Incomp H x y ∧ Incomp H x z ∧ Incomp H y z

theorem TriangleMarks.three (h : TriangleMarks H b) : 3 ≤ weight H b := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,-⟩ := h
  obtain ⟨hx,bx⟩ := mem_anchors.mp hx
  obtain ⟨hy,by'⟩ := mem_anchors.mp hy
  obtain ⟨hz,bz⟩ := mem_anchors.mp hz
  exact marks_three hx hy hz bx by' bz xy xz yz

theorem exact_marks (hx : x ∈ anchors H b) (hy : y ∈ anchors H b)
    (hz : z ∈ anchors H b) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (w : weight H b ≤ 3) : anchors H b = {x,y,z} := by
  have sub := Finset.insert_subset_iff.mpr ⟨hx,Finset.insert_subset_iff.mpr ⟨hy,Finset.singleton_subset_iff.mpr hz⟩⟩
  apply (Finset.eq_of_subset_of_card_le sub _).symm
  rw [Finset.card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩]
  exact (anchors_card_le H b).trans w

theorem TriangleMarks.free (h : TriangleMarks H b) (l : Light M N) (he : Prior M)
    (a : Allowed H) (c : Connected H) (s : Sufficient H b) (lm : LowMarks H b)
    (hm : H.card < M) (hn : H.card < N) (v : cost H b ≤ 183)
    (w : weight H b = 3) : CutFree H := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ip,iq,-⟩ := h
  have eq := exact_marks hx hy hz xy xz yz w.le
  obtain ⟨hx,bx⟩ := mem_anchors.mp hx
  apply l.hub he a c s lm hm hn (.inr ⟨v,w.ge⟩) hx bx
  intro t ht bt tx
  have hmem : t ∈ anchors H b := mem_anchors.mpr ⟨ht,bt⟩
  rw [eq] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with rfl|rfl|rfl
  · contradiction
  · exact ip
  · exact iq

theorem TriangleMarks.one (h : TriangleMarks H b) (l : Light M N) (he : Prior M)
    (a : Allowed H) (c : Connected H) (s : Sufficient H b) (lm : LowMarks H b)
    (hm : H.card + 2 < M) (hn : H.card + 2 < N) (v : cost H b ≤ 128)
    (w : weight H b = 3) : Vector H 3 1 1 ∧ cost H b = 97 := by
  have cf := h.free l he a c s lm (by omega) (by omega) (by omega) w
  have vc := cost_eq H b
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ip,iq,ir⟩ := h
  obtain ⟨hx,bx⟩ := mem_anchors.mp hx
  obtain ⟨hy,by'⟩ := mem_anchors.mp hy
  obtain ⟨hz,bz⟩ := mem_anchors.mp hz
  have hc := l.incomp_three he a cf hm hn (by omega) hx hy hz (lm _ hx bx)
    (lm _ hy by') (lm _ hz bz) ip iq ir
  obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp hc
  have hh := a.inA.1.card3 e (Finset.mem_singleton_self _)
  have := value_single hh
  exact ⟨⟨by rw [verts_singleton,hh],hc,tau_singleton hh⟩,by omega⟩

theorem UsesPositive (s : UsesMarks T b D) (hx : x ∈ verts D) : 0 < b x :=
  lt_of_lt_of_le (one_le_deg hx) (s.count x (s.onVerts hx))

theorem Trio.side (s : Trio T D b) (he : Prior M) (hm : T.card < M)
    (v : cost T b ≤ 249) (ha : A ∈ comps T) (hb : B ∈ comps T)
    (ne : A ≠ B) (hit : ∀ e ∈ D, A ∈ meetingPieces T e ∧ B ∈ meetingPieces T e) :
    TriangleMarks A (restrictMarks A b) := by
  have av : ∀ e ∈ D, CanMeet B {e} := by
    intro e he'
    obtain ⟨x,hx,hx'⟩ := met_point (hit e he').2
    refine meet_one (he.anchor (s.a.component hb) (s.s.component hb) ?_ ?_ hx' ?_) hx
    · exact (Finset.card_le_card (isClosedIn_of_mem_comps hb).1).trans hm.le
    · rw [cost_restrict]
      exact (he.budget s.a s.s hm hb).trans v
    rw [restrictMarks_apply hx']
    exact UsesPositive s.used (mem_verts_of_mem he' hx)
  obtain ⟨e,f,g,ef,eg,fg,ed⟩ := Finset.card_eq_three.mp s.count
  have ed' : e ∈ D := by rw [ed]; simp
  have fd : f ∈ D := by rw [ed]; simp
  have gd : g ∈ D := by rw [ed]; simp
  have has : ∀ e ∈ D, ∃ x ∈ e, x ∈ anchors A (restrictMarks A b) := by
    intro e he'
    obtain ⟨x,hx,hx'⟩ := met_point (hit e he').1
    refine ⟨x,hx,mem_anchors.mpr ⟨hx',?_⟩⟩
    rw [restrictMarks_apply hx']
    exact UsesPositive s.used (mem_verts_of_mem he' hx)
  obtain ⟨x,hx,xa⟩ := has e ed'
  obtain ⟨y,hy,ya⟩ := has f fd
  obtain ⟨z,hz,za⟩ := has g gd
  have diff : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → ∀ x ∈ e, ∀ y ∈ f, x ≠ y := by
    intro e h f h' n x hx y hy heq
    exact Finset.disjoint_left.mp (s.dis e h f h' n) hx (heq ▸ hy)
  have fail : ∀ {e f g : link} {p q : ℝ}, p ∈ e → q ∈ f → g ∈ D →
      D = {e,f} ∪ ({g}:sys) → Incomp A p q := by
    intro e f g p q hp hq hg eq
    by_contra no
    exact s.bad (eq.symm ▸ two_choices s.a.inA ha hb ne (pair_meet hp hq no) (av g hg))
  refine ⟨x,xa,y,ya,z,za,diff _ ed' _ fd ef _ hx _ hy,diff _ ed' _ gd eg _ hx _ hz,
    diff _ fd _ gd fg _ hy _ hz,fail hx hy gd ?_,fail hx hz fd ?_,fail hy hz ed' ?_⟩ <;>
    rw [ed] <;> ext <;> simp <;> tauto

#print axioms Trio.side
#print axioms TriangleMarks.one
end PA757.Review.Psi
