module

public import CubicDual
public import DoubleFork
public import RestoreLinks

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
A cubic deletion with two components and one or two crossing links.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K D A B : System α}
  {e f g : Finset α} {b : α → ℕ} {x p q r z : α}

theorem CubicPorts.ne_of_links (h : CubicPorts H K D b x)
    (he : e ∈ D) (hf : f ∈ D) (hef : e ≠ f) (hp : p ∈ e) (hq : q ∈ f) : p ≠ q :=
  fun h' => Finset.disjoint_left.mp (h.disjoint he hf hef) hp (h'.symm ▸ hq)

namespace CubicDual

theorem endpoints (h : CubicDual H K D A B b x) (he : e ∈ D) (ce : BothSides A B e) :
    ∃ p ∈ verts A, ∃ q ∈ verts B, e = {p,q} := by
  obtain ⟨p,hp⟩ := ce.left
  obtain ⟨q,hq⟩ := ce.right
  obtain ⟨hpe,hp⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqe,hq⟩ := Finset.mem_inter.mp hq
  have hpq : p ≠ q := fun h' => Finset.disjoint_left.mp h.distinct hp (h'.symm ▸ hq)
  refine ⟨p,hp,q,hq,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hpe,hqe]
  · rw [Finset.card_pair hpq,h.ports.pairs e he]

theorem no_two_inside (h : CubicDual H K D A B b x) (t : PortOrder D e f g)
    (ce : BothSides A B e) (hf : f ⊆ verts A) (hg : g ⊆ verts A) : False := by
  obtain ⟨p,hp,q,_,rfl⟩ := h.endpoints t.he ce
  have hsub : ((verts B).filter fun y => 0 < restrictMarks B b y) ⊆ {q} := by
    intro y hy
    obtain ⟨hy,hby⟩ := Finset.mem_filter.mp hy
    rw [restrictMarks_apply hy] at hby
    have hn : y ∉ verts A := fun hh => Finset.disjoint_left.mp h.distinct hh hy
    obtain ⟨i,hi,hyi⟩ := in_verts_iff.mp (h.ports.full y (verts_mono h.swap.sub hy) hby)
    rw [t.eq h.ports.count] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (Finset.mem_insert.mp hyi).resolve_left (fun hyp => hn (hyp.symm ▸ hp))
    · exact (hn (hf hyi)).elim
    · exact (hn (hg hyi)).elim
  have h2 := h.swap.marks.two_le_marked h.swap.conn.1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h1
  omega

theorem fork (h : CubicDual H K D A B b x) (t : PortOrder D e {p,q} g)
    (hpq : p ≠ q) (hz : z ∈ e ∩ verts A) (hf : ({p,q} : Finset α) ⊆ verts A)
    (hg : (g ∩ verts B).Nonempty) : Fork A z p q := by
  have hpf : p ∈ ({p,q} : Finset α) := by simp
  have hqf : q ∈ ({p,q} : Finset α) := by simp
  obtain ⟨hze,hzA⟩ := Finset.mem_inter.mp hz
  exact ⟨hzA,hf hpf,hf hqf,
    (deg_mono h.sub _).trans (h.ports.small t.he hze),
    (deg_mono h.sub _).trans (h.ports.small t.hf hpf),
    (deg_mono h.sub _).trans (h.ports.small t.hf hqf),
    h.ports.ne_of_links t.he t.hf t.ef hze hpf,h.ports.ne_of_links t.he t.hf t.ef hze hqf,
    hpq,fun hadj => h.ports.free _ t.hf (h.ports.pairs _ t.hf) p hpf q hqf
      (adjGraph_mono h.sub hadj),
    h.incomp t hz (Finset.mem_inter.mpr ⟨hpf,hf hpf⟩) hg,
    h.incomp t hz (Finset.mem_inter.mpr ⟨hqf,hf hqf⟩) hg⟩

theorem pair_cost (h : CubicDual H K D A B b x) (t : PortOrder D e f g)
    (he : (e ∩ verts A).Nonempty) (hf : (f ∩ verts A).Nonempty)
    (hg : (g ∩ verts B).Nonempty) : 1 ≤ Excess A b := by
  obtain ⟨p,hp⟩ := he
  obtain ⟨q,hq⟩ := hf
  obtain ⟨hpe,hpa⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqf,hqa⟩ := Finset.mem_inter.mp hq
  by_contra! hu
  have hm := h.order
  have hv : ({p,q} : Finset α) ⊆ verts A := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hpa,hqa]
  have hmk : ∀ a ∈ ({p,q} : Finset α), 0 < restrictMarks A b a := by
    intro a ha
    rw [restrictMarks_apply (hv ha)]
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact h.ports.marked t.he hpe
    · exact h.ports.marked t.hf hqf
  obtain ⟨T,ht,hs⟩ := Low.prescribe_zero h.ports.low h.ports.minH.earlier
    h.ha h.marks (by omega) (by omega) (by rw [excess_restrict]; omega) hv hmk
  exact h.incomp t hp hq hg T ht ⟨hs (by simp),hs (by simp)⟩

variable [Infinite α]

theorem fork_cost (h : CubicDual H K D A B b x) (t : PortOrder D e f g)
    (he : (e ∩ verts A).Nonempty) (hf : f ⊆ verts A) (hg : (g ∩ verts B).Nonempty) :
    5 ≤ Excess A b := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp (h.ports.pairs _ t.hf)
  have hf' := h.fork t hpq hz hf hg
  have hm := h.order
  by_contra! hu
  exact NoMarkedLeaf.noFork (Low.noMarkedLeaf h.ports.low h.ports.minH.earlier)
    h.ha h.conn h.marks (by rw [excess_restrict]; omega) (by omega) (by omega)
    (by rw [restrictMarks_apply hf'.hz]; exact h.ports.marked t.he (Finset.mem_inter.mp hz).1)
    (by rw [restrictMarks_apply hf'.hp]; exact h.ports.marked t.hf (by simp))
    (by rw [restrictMarks_apply hf'.hq]; exact h.ports.marked t.hf (by simp)) hf'

theorem one_cross (h : CubicDual H K D A B b x) (t : PortOrder D e f g)
    (ce : BothSides A B e) (hf : f ⊆ verts A) (hg : g ⊆ verts B) : False := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < f.card by rw [h.ports.pairs _ t.hf]; omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < g.card by rw [h.ports.pairs _ t.hg]; omega)
  have := h.fork_cost t ce.left hf ⟨q,Finset.mem_inter.mpr ⟨hq,hg hq⟩⟩
  have := h.swap.fork_cost t.back ce.right hg ⟨p,Finset.mem_inter.mpr ⟨hp,hf hp⟩⟩
  have := h.budget
  omega

theorem two_cross (h : CubicDual H K D A B b x) (t : PortOrder D e f g)
    (ce : BothSides A B e) (hf : f ⊆ verts A) (cg : BothSides A B g) : False := by
  obtain ⟨z,hz⟩ := ce.left
  obtain ⟨s,hs⟩ := cg.left
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp (h.ports.pairs _ t.hf)
  have hfz := h.fork t hpq hz hf cg.right
  have hfs := h.fork t.front.back.front hpq hs hf ce.right
  have hze := (Finset.mem_inter.mp hz).1
  have hsg := (Finset.mem_inter.mp hs).1
  have hzs := h.ports.ne_of_links t.he t.hg t.eg hze hsg
  have hb := h.swap.pair_cost t.back ce.right cg.right
    ⟨p,Finset.mem_inter.mpr ⟨by simp,hfz.hp⟩⟩
  have hu := h.budget
  have hm := h.order
  exact NoMarkedLeaf.noDoubleFork (Low.noMarkedLeaf h.ports.low h.ports.minH.earlier)
    h.ha h.conn h.marks (by rw [excess_restrict]; omega) hm (by omega)
    (by rw [restrictMarks_apply hfz.hz]; exact h.ports.marked t.he hze)
    (by rw [restrictMarks_apply hfz.hp]; exact h.ports.marked t.hf (by simp))
    (by rw [restrictMarks_apply hfz.hq]; exact h.ports.marked t.hf (by simp))
    (by rw [restrictMarks_apply hfs.hz]; exact h.ports.marked t.hg hsg) hfz hfs hzs

end CubicDual
end PA757
