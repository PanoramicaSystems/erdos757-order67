import MatchPick
/- Every deletion chart with no point lost lifts by a listed augmentation.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def openPair (G : Grid) (i j : ℕ) := G.all fun e => !(e.contains i && e.contains j)

def candidates (n : ℕ) (G : Grid) := (List.range n).flatMap fun i =>
  ((List.range n).filter fun j => decide (i < j) && openPair G i j).map fun j => [i,j]

def augment (n d : ℕ) (G : Grid) :=
  (choices d (candidates n G)).map fun E => G ++ cone n E

theorem candidates_small (n : ℕ) (G : Grid) : bounded n (candidates n G) := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  have := List.mem_range.mp (List.mem_filter.mp hj).1
  simp_all

theorem pool_mem (hi : i < n) (hj : j < n) (ne : i ≠ j)
    (apart : ∀ e ∈ G, i ∈ e → j ∉ e) :
    {f n,f i,f j} ∈ build f (cone n (candidates n G)) := by
  have aux {i j : ℕ} (h : i < j) (b : j < n) (a : ∀ e ∈ G, i ∈ e → j ∉ e) :
      {f n,f i,f j} ∈ build f (cone n (candidates n G)) := by
    refine cone_mem.mpr ⟨[i,j],List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (h.trans b),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr b,
        (Bool.and_eq_true ..).mpr ⟨decide_eq_true h,?_⟩⟩,rfl⟩⟩,by simp⟩
    apply List.all_eq_true.mpr
    intro e he
    by_cases h : i ∈ e
    · simp [a e he h]
    simp [h]
  rcases lt_or_gt_of_ne ne with h|h
  · exact aux h hj apart
  rw [Finset.pair_comm (f i)]
  exact aux h hi (fun e he hj hi => apart e he hi hj)

theorem lifts (a : InA H) (dx : deg H x = m) (hx : x ∈ verts H) (order : (verts H).card = n+1)
    (c : Chart (del H {x}) G n f) : ∃ L ∈ augment n m G, Model L H := by
  let K := del H {x}
  let g := fun i => if i = n then x else f i
  have gn : g n = x := by simp [g]
  have agree : ∀ i < n, g i = f i := fun i hi => ite_eq_right hi.ne
  have miss : ∀ i < n, g i ≠ g n := by
    intro i hi
    rw [gn,agree i hi]
    exact fun eq => Finset.disjoint_left.mp (disjoint_verts_del H {x}) (c.vert hi) (Finset.mem_singleton.mpr eq)
  have same : K = build g G := c.eq.trans (build_congr c.small agree).symm
  have kv : verts K = (verts H).erase x := by
    have ss : verts K ⊆ (verts H).erase x := fun _ hy => Finset.mem_erase.mpr
      ⟨fun eq => Finset.disjoint_left.mp (disjoint_verts_del H {x}) hy
        (Finset.mem_singleton.mpr eq),verts_mono (del_subset H {x}) hy⟩
    refine Finset.eq_of_subset_of_card_le ss ?_
    have cv : (verts K).card = n := by rw [c.onto,Finset.card_image_of_injOn c.inj,Finset.card_range]
    have := Finset.card_erase_add_one hx
    omega
  have lift : ∀ p ∈ verts H, x ≠ p → ∃ i < n, g i = p := by
    intro p hp ne
    obtain ⟨i,hi,eq⟩ := c.point (by rw [kv];exact Finset.mem_erase.mpr ⟨ne.symm,hp⟩)
    exact ⟨i,hi,(agree i hi).trans eq⟩
  have sub : H \ K ⊆ build g (cone n (candidates n G)) := by
    intro u hu
    have xu := spoke hu
    have uh := (Finset.mem_sdiff.mp hu).1
    obtain ⟨p,q,xp,xq,pq,eq⟩ := exists_eq_triple (a.1.card3 _ uh) xu
    obtain ⟨i,hi,gi⟩ := lift p (mem_verts_of_mem uh (by rw [eq];simp)) xp
    obtain ⟨j,hj,gj⟩ := lift q (mem_verts_of_mem uh (by rw [eq];simp)) xq
    have neq : i ≠ j := fun h => pq (gi.symm.trans ((congrArg g h).trans gj))
    have apart : ∀ e ∈ G, i ∈ e → j ∉ e := by
      intro e he ie je
      have hg : put g e ∈ K := by rw [same];exact build_mem.mpr ⟨_,he,rfl⟩
      have same' := eq_of_two_common a.1 uh (del_subset _ _ hg) pq
        (by rw [eq];simp) (by rw [eq];simp) (put_mem.mpr ⟨_,ie,gi⟩) (put_mem.mpr ⟨_,je,gj⟩)
      exact (Finset.mem_sdiff.mp hu).2 (same'.symm ▸ hg)
    simpa only [gn,gi,gj,← eq] using (pool_mem (f:=g) hi hj neq apart)
  have count : (H \ K).card = m := (single_loss_eq H x).trans dx
  obtain ⟨L,hl,eq⟩ := choices_full (a.mono Finset.sdiff_subset) sub miss (candidates_small _ _) count
  refine ⟨_,List.mem_map.mpr ⟨L,hl,rfl⟩,g,?_⟩
  rw [build_append,← eq,← same,Finset.union_comm,Finset.sdiff_union_of_subset (del_subset _ _)]

#print axioms lifts
end PA757.Review.Tables
