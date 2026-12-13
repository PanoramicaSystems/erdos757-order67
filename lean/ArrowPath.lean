module

public import ArrowAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
Any directed path of length two on leaves with disjoint supports forces
the seven-edge configuration. The arrow between its ends is unnecessary.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α}
    {u v w x b y z s t l a c d e : α}

omit [DecidableEq α] in
theorem SepLeaves.symm (h : SepLeaves H u v) : SepLeaves H v u :=
  fun _ hf hv _ hg hu => (h _ hg hu _ hf hv).symm

structure ArrowShape (H : System α) (u v x b y z s t : α) : Prop where
  left : ({u,x,b} : Finset α) ∈ H
  right : ({v,y,z} : Finset α) ∈ H
  first : ({x,y,s} : Finset α) ∈ H
  second : ({x,z,t} : Finset α) ∈ H
  side : ({b,s,t} : Finset α) ∈ H

structure SevenShape (H : System α) (u v w x b y z s l t : α) : Prop where
  left : ({u,x,b} : Finset α) ∈ H
  middle : ({v,y,z} : Finset α) ∈ H
  right : ({w,s,l} : Finset α) ∈ H
  core : ({x,y,s} : Finset α) ∈ H
  xy : ({x,z,t} : Finset α) ∈ H
  xs : ({b,s,t} : Finset α) ∈ H
  ys : ({y,l,t} : Finset α) ∈ H

theorem Arrow.shape (h : Arrow H u v) : ∃ x b y z s t, ArrowShape H u v x b y z s t := by
  obtain ⟨x,b,y,z,s,t,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨x,b,y,z,s,t,h₁,h₂,h₃,h₄,h₅⟩

theorem ArrowShape.flip (h : ArrowShape H u v x b y z s t) :
    ArrowShape H u v x b z y t s := by
  refine ⟨h.left,?_,h.second,h.first,?_⟩
  · rw [Finset.pair_comm z y]; exact h.right
  · rw [Finset.pair_comm t s]; exact h.side

theorem ArrowShape.star (h : ArrowShape H u v x b y z s t) (ha : Allowed H)
    (hs : SepLeaves H u v) : Star3 H x u b y s z t := by
  have hd := hs _ h.left (by simp) _ h.right (by simp)
  have h₁ : ({x,u,b} : Finset α) ∈ H := by rw [Finset.insert_comm]; exact h.left
  have hxy : x ∉ ({v,y,z} : Finset α) :=
    Finset.disjoint_left.mp hd (by simp)
  have hy : y ∉ ({x,u,b} : Finset α) := by
    rw [Finset.insert_comm]
    exact Finset.disjoint_right.mp hd (by simp)
  have hz : z ∉ ({x,u,b} : Finset α) := by
    rw [Finset.insert_comm]
    exact Finset.disjoint_right.mp hd (by simp)
  have n₁₂ : ({x,u,b} : Finset α) ≠ {x,y,s} := fun he => hy (by rw [he]; simp)
  have n₁₃ : ({x,u,b} : Finset α) ≠ {x,z,t} := fun he => hz (by rw [he]; simp)
  have n₂₃ : ({x,y,s} : Finset α) ≠ {x,z,t} := by
    intro he
    have hh := eq_of_two_common ha.inA.1 h.first h.right (triple_ne ha.inA.1 h.right).2.2
      (by simp) (by rw [he]; simp) (by simp) (by simp)
    exact hxy (by rw [← hh]; simp)
  exact star3_of_edges (Nat.le_antisymm (ha.subcubic x)
    (three_le_deg h₁ h.first h.second (by simp) (by simp) (by simp) n₁₂ n₁₃ n₂₃))
    h₁ h.first h.second n₁₂ n₁₃ n₂₃

theorem pair_of_same_first (ha : IsL3 H) (he : ({x,b,y} : Finset α) ∈ H)
    (h : ({x,b,y} : Finset α) = {x,z,t}) :
    (b = z ∧ y = t) ∨ (b = t ∧ y = z) := by
  obtain ⟨hxb,hxy,hby⟩ := triple_ne ha he
  apply pair_of_tri_eq (w := x) _ hxb.symm hxy.symm hby
  rw [Finset.pair_comm y x,Finset.insert_comm b x,h,Finset.pair_comm t x,Finset.insert_comm z x]

theorem ArrowShape.aligned (h : ArrowShape H u v x b y z s t)
    (k : ArrowShape H v w y z a l c d) (ha : Allowed H) (suw : SepLeaves H u w)
    (heq : ({y,x,s} : Finset α) = {y,a,c}) :
    SevenShape H u v w x b y z s l t := by
  have hd := suw _ h.left (by simp) _ k.right (by simp)
  have hxa : x ≠ a := fun hh => Finset.disjoint_left.mp hd
    (show x ∈ _ by simp) (by rw [hh]; simp)
  have hs : ({y,x,s} : Finset α) ∈ H := by rw [Finset.insert_comm]; exact h.first
  obtain ⟨hxc,hsa⟩ := (pair_of_same_first ha.inA.1 hs heq).resolve_left (fun h => hxa h.1)
  subst c
  subst a
  have ht : ({x,z,d} : Finset α) ∈ H := by rw [Finset.insert_comm]; exact k.side
  have hxt := triple_ne ha.inA.1 h.second
  have htd := eq_of_two_common ha.inA.1 h.second ht hxt.1 (by simp) (by simp) (by simp) (by simp)
  have he : t = d := by
    have hu : t ∈ ({x,z,d} : Finset α) := by rw [← htd]; simp
    simpa [Ne.symm hxt.2.1, Ne.symm hxt.2.2] using hu
  subst d
  exact ⟨h.left,h.right,k.right,h.first,h.second,h.side,k.second⟩

theorem ArrowShape.chain (h : ArrowShape H u v x b y z s t)
    (k : ArrowShape H v w y z a l c d) (ha : Allowed H) (suv : SepLeaves H u v)
    (suw : SepLeaves H u w) (svw : SepLeaves H v w) :
    ∃ l, SevenShape H u v w x b y z s l t := by
  have hs : ({y,x,s} : Finset α) ∈ H := by rw [Finset.insert_comm]; exact h.first
  rcases (k.star ha svw).eq_of_mem _ hs (by simp) with h'|h'|h'
  · have hd := suv _ h.left (by simp) _ h.right (by simp)
    have hh : x ∈ ({y,v,z} : Finset α) := by rw [← h']; simp
    rw [Finset.insert_comm] at hh
    exact (Finset.disjoint_left.mp hd (by simp) hh).elim
  · exact ⟨l,h.aligned k ha suw h'⟩
  · exact ⟨a,h.aligned k.flip ha suw h'⟩

theorem Arrow.path (h : Arrow H u v) (k : Arrow H v w) (ha : Allowed H)
    (dv : deg H v = 1) (suv : SepLeaves H u v) (suw : SepLeaves H u w)
    (svw : SepLeaves H v w) : ∃ x b y z s l t, SevenShape H u v w x b y z s l t := by
  obtain ⟨x,b,y,z,s,t,hf⟩ := h.shape
  obtain ⟨y',z',a,l,c,d,hg⟩ := k.shape
  have hv := leaf_only dv hg.left (by simp) hf.right (by simp)
  rcases pair_of_same_first ha.inA.1 hf.right hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨l,hh⟩ := hf.chain hg ha suv suw svw
    exact ⟨_,_,_,_,_,_,_,hh⟩
  · obtain ⟨l,hh⟩ := hf.flip.chain hg ha suv suw svw
    exact ⟨_,_,_,_,_,_,_,hh⟩

end PA757
