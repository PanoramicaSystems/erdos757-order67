import Window
import Leaf

/-! Bookkeeping on the lower family G after removing the last three path edges.
All ground sets are explicit, including possible isolates. -/
namespace Descent
open Liu757 OpenProblemsLab.HY

theorem in_verts_pos {G : Fam} {x : ℕ} (h : 0 < deg G x) : x ∈ verts G := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp h
  exact mem_verts.mpr ⟨e,Finset.mem_filter.mp he⟩

theorem lower_deg {G K : Fam} (h : K ⊆ G) (x : ℕ) : deg K x ≤ deg G x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem del_ground {K : Fam} {V I : Pts} (h : verts K ⊆ V) :
    verts (del K I) ⊆ V \ I := by
  intro z hz
  exact Finset.mem_sdiff.mpr ⟨h (verts_mono (del_subset K I) hz),
    Finset.disjoint_left.mp (verts_del_disjoint K I) hz⟩

theorem Frame.add_count {A : ℕ → Fam} {L S : Pts} (f : Frame A L S)
    {b : ℕ} (bl : b ∉ L) (bs : b ∉ S) {R : Fam} (hd : Disjoint L (verts R)) :
    (A b ∪ R).card = L.card + R.card := by
  have d : Disjoint (A b) R := by
    refine Finset.disjoint_left.mpr ?_
    intro e ha hr
    exact f.privatePt b bl bs e ha (hd.symm.mono_left (subset_verts hr))
  rw [Finset.card_union_of_disjoint d, f.count b bl bs]

theorem Frame.on_ground {A : ℕ → Fam} {L S : Pts} (f : Frame A L S)
    {b : ℕ} (bl : b ∉ L) (bs : b ∉ S) {R : Fam} {V : Pts} (sub : verts R ⊆ V)
    (bv : b ∈ V) (sv : S ⊆ V) : verts (A b ∪ R) ⊆ L ∪ V := by
  rw [verts_union, f.vertsA b bl bs]
  exact Finset.union_subset (Finset.insert_subset (Finset.mem_union_right _ bv)
    (Finset.union_subset_union (Finset.Subset.refl L) sv)) (sub.trans Finset.subset_union_right)

theorem verts_ins {e V : Pts} {R : Fam} (he : e ⊆ V) (hr : verts R ⊆ V) :
    verts (insert e R) ⊆ V := by
  intro x hx
  obtain ⟨f,hf,xf⟩ := mem_verts.mp hx
  rcases Finset.mem_insert.mp hf with h|h
  · exact he (h ▸ xf)
  · exact hr (subset_verts h xf)

theorem new_edge {e : Pts} {R : Fam} {x : ℕ} (hn : x ∉ verts R) (hx : x ∈ e) :
    e ∉ R := fun he => hn (subset_verts he hx)

namespace Window
variable {H : Fam} (p : Window H)

theorem lowV : deg p.G p.v = 1 := p.leaves _ (by simp)
theorem lowW : deg p.G p.w = 1 := p.leaves _ (by simp)
theorem vg : p.v ∈ verts p.G := in_verts_pos (by rw [p.lowV]; decide)
theorem wg : p.w ∈ verts p.G := in_verts_pos (by rw [p.lowW]; decide)
theorem yg : p.y ∈ verts p.G := in_verts_pos (by have := p.high; omega)
theorem vn : p.v ∉ p.S := fun a => Finset.disjoint_left.mp p.side a (by simp)
theorem wn : p.w ∉ p.S := fun a => Finset.disjoint_left.mp p.side a (by simp)
theorem yn : p.y ∉ p.S := by
  intro hy
  have := p.leaves p.y (by simp [hy])
  have := p.high
  omega

theorem bg : p.b ∉ verts p.G := Finset.disjoint_left.mp p.gone (by simp)
theorem cg : p.c ∉ verts p.G := Finset.disjoint_left.mp p.gone (by simp)
theorem dg : p.d ∉ verts p.G := Finset.disjoint_left.mp p.gone (by simp)
theorem bs : p.b ∉ p.S := fun h => p.bg (p.bounds h)
theorem cs : p.c ∉ p.S := fun h => p.cg (p.bounds h)
theorem bl : p.b ∉ p.L := Finset.disjoint_left.mp p.fresh.symm (by simp)
theorem lg : Disjoint p.L (verts p.G) :=
  p.fresh.mono_right (by intro x hx; simp [hx])
theorem wl : p.w ∉ p.L := Finset.disjoint_left.mp p.lg.symm p.wg
theorem vw : p.v ≠ p.w := by have h := p.nd; simp at h; tauto
theorem vy : p.v ≠ p.y := by have h := p.nd; simp at h; tauto
theorem wy : p.w ≠ p.y := by have h := p.nd; simp at h; tauto
theorem bc : p.b ≠ p.c := by have h := p.nd; simp at h; tauto
theorem bd : p.b ≠ p.d := by have h := p.nd; simp at h; tauto
theorem cd : p.c ≠ p.d := by have h := p.nd; simp at h; tauto

theorem largeG : 3 < (verts p.G).card := by
  have hs : insert p.v (insert p.w p.S) ⊆ verts p.G :=
    Finset.insert_subset p.vg (Finset.insert_subset p.wg p.bounds)
  have h := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp [p.vw,p.vn]),
      Finset.card_insert_of_notMem p.wn] at h
  have := p.frame.size
  omega

theorem gsub : p.G ⊆ H := by
  conv_rhs => rw [p.shape]
  exact fun _ he => Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)))

theorem hcount : H.card = p.L.card + (p.G.card + 3) := by
  have hl : Disjoint p.L (verts (insert ({p.b,p.c,p.v} : Pts)
        (insert {p.c,p.d,p.w} (insert {p.d,p.y,p.z} p.G)))) := by
    apply p.fresh.mono_right
    apply verts_ins
    · simp [p.vg]
    apply verts_ins
    · simp [Finset.insert_subset_iff,p.wg]
    apply verts_ins
    · simp [Finset.insert_subset_iff,p.yg,p.last]
    intro z hz
    simp [hz]
  have hd : ({p.d,p.y,p.z} : Pts) ∉ p.G := new_edge p.dg (by simp)
  have hc : p.c ∉ verts (insert ({p.d,p.y,p.z} : Pts) p.G) := by
    intro h
    obtain ⟨f,hf,hx⟩ := mem_verts.mp h
    rcases Finset.mem_insert.mp hf with rfl|h'
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      have := p.nd
      simp at this
      tauto
    exact p.cg (subset_verts h' hx)
  have hb : p.b ∉ verts (insert ({p.c,p.d,p.w} : Pts) (insert {p.d,p.y,p.z} p.G)) := by
    intro h
    obtain ⟨f,hf,hx⟩ := mem_verts.mp h
    simp only [Finset.mem_insert] at hf
    have := p.nd
    simp at this
    rcases hf with rfl|rfl|h'
    · simp at hx; tauto
    · simp at hx; tauto
    exact p.bg (subset_verts h' hx)
  conv_lhs => rw [p.shape]
  rw [p.frame.add_count p.bl p.bs hl, Finset.card_insert_of_notMem (new_edge hb (by simp)),
    Finset.card_insert_of_notMem (new_edge hc (by simp)), Finset.card_insert_of_notMem hd]

def ground : Pts := (verts p.G).erase p.y
def lower : Fam := del p.G {p.y}

theorem lower_sub : p.lower ⊆ p.G := del_subset .. 
theorem lower_v : verts p.lower ⊆ p.ground := by
  simpa [lower,ground,Finset.sdiff_singleton_eq_erase] using
    (del_ground (I := {p.y}) (K := p.G) (Finset.Subset.refl _))
theorem ground_size : p.ground.card + 1 = p.G.card + 2 :=
  (Finset.card_erase_add_one p.yg).trans p.gap
theorem ground_sub : p.ground ⊆ verts p.G := Finset.erase_subset ..
theorem lowcount : p.lower.card + deg p.G p.y = p.G.card := by
  have h : Inc p.G {p.y} = p.G.filter (p.y ∈ ·) := by
    ext e
    simp [mem_inc]
  have hi := inc_card_add_del p.G {p.y}
  rw [h, Nat.add_comm] at hi
  exact hi

theorem smallSide : insert p.v (insert p.w p.S) ⊆ p.ground :=
  Finset.insert_subset (Finset.mem_erase.mpr ⟨p.vy,p.vg⟩) (Finset.insert_subset
    (Finset.mem_erase.mpr ⟨p.wy,p.wg⟩)
    (fun _ hz => Finset.mem_erase.mpr ⟨fun eq => p.yn (eq ▸ hz),p.bounds hz⟩))

end Window
end Descent
