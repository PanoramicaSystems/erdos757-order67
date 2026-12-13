import CoverBits
/- Pass a chart through deletion while keeping the original names.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def omitLabel (G : Grid) (j : ℕ) := G.filter (fun e => !(e.contains j))

structure Slice (K : sys) (L : Grid) (n : ℕ) (f : ℕ → ℝ) : Prop where
  eq : K = build f L
  small : bounded n L
  same : ∀ {i j}, i < n → j < n → f i = f j → i = j
  nd : (L.map (put f)).Nodup

theorem Chart.slice (c : Chart H G n f) (m : G.length = H.card) : Slice H G n f :=
  ⟨c.eq,c.small,c.same,c.nd m⟩

theorem Chart.omit (c : Chart H G n f) (m : G.length = H.card) (hj : j < n) :
    Slice (del H {f j}) (omitLabel G j) n f := by
  have sub : (omitLabel G j).Sublist G := List.filter_sublist
  refine ⟨?_,List.all_eq_true.mpr (fun _ h => List.all_eq_true.mp c.small _ (sub.subset h)),
    c.same,(c.nd m).sublist (sub.map _)⟩
  ext u
  rw [del,Finset.mem_filter,c.eq,build_mem,build_mem,Finset.disjoint_singleton_right]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,miss⟩
    refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,rfl⟩
    have : j ∉ e := mt (c.mem hj he).mpr miss
    simp [this]
  rintro ⟨e,he,rfl⟩
  obtain ⟨he,no⟩ := List.mem_filter.mp he
  exact ⟨⟨_,he,rfl⟩,mt (c.mem hj he).mp (fun h => by simp [h] at no)⟩

namespace Slice
variable (c : Slice H G n f)
include c

theorem mem (hi : i < n) (he : e ∈ G) : f i ∈ put f e ↔ i ∈ e := by
  refine ⟨fun h => ?_,fun h => put_mem.mpr ⟨_,h,rfl⟩⟩
  obtain ⟨j,hj,eq⟩ := put_mem.mp h
  exact c.same (within c.small he hj) hi eq ▸ hj

theorem point (hx : x ∈ verts H) : ∃ i < n, f i = x := by
  rw [c.eq] at hx
  obtain ⟨i,hi,h⟩ := Finset.mem_image.mp (build_sub c.small f hx)
  exact ⟨_,Finset.mem_range.mp hi,h⟩

theorem degree (hi : i < n) : deg H (f i) = occ G i := by
  rw [deg,c.eq,build,c.nd.card_eq_countP,List.countP_map]
  apply List.countP_congr
  intro e he
  change decide (f i ∈ put f e) = true ↔ e.contains i = true
  rw [decide_eq_true_eq,c.mem hi he,List.contains_iff_mem]

theorem share (notOpen : openPair G i j = false) : Share H (f i) (f j) := by
  by_contra no
  have b : openPair G i j := by
    apply List.all_eq_true.mpr
    intro e he
    by_cases q : i ∈ e
    · have ed : put f e ∈ H := c.eq.symm ▸ build_mem.mpr ⟨_,he,rfl⟩
      have nn : j ∉ e := fun q' => no ⟨_,ed,put_mem.mpr ⟨i,q,rfl⟩,put_mem.mpr ⟨j,q',rfl⟩⟩
      simp [nn]
    simp [q]
  exact Bool.noConfusion (notOpen.symm.trans b)
end Slice

#print axioms Chart.omit
end PA757.Review.Tables
