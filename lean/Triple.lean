module

public import TripleFork
public import Arrows

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
Section 5. Three mutually incompatible low terminals force a single edge.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α} {x y z : α} {M : ℕ}

theorem TripleSetup.impossible [Infinite α] (h : TripleSetup H M)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hz : z ∈ verts H)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (dz : deg H z ≤ 2)
    (ixy : Incomp H x y) (ixz : Incomp H x z) (iyz : Incomp H y z) : False := by
  have hx' := h.leaf hx hy hz xy xz yz dx dy dz ixy ixz iyz
  have hy' := h.leaf hy hx hz xy.symm yz xz dy dx dz ixy.symm iyz ixz
  have hz' := h.leaf hz hx hy xz.symm yz.symm xy dz dx dy ixz.symm iyz.symm ixy
  have sxy := h.separated xy hx' hy'
  have sxz := h.separated xz hx' hz'
  have syz := h.separated yz hy' hz'
  have hm : H.card < M := by have := h.order; omega
  exact Low.noArrows h.low h.earlier h.allowed h.free h.order h.value
    hx' hy' hz' sxy sxz syz
    (Merge.direct h.earlier h.allowed h.free hm h.value hx' hy' sxy ixy)
    (Merge.direct h.earlier h.allowed h.free hm h.value hx' hz' sxz ixz)
    (Merge.direct h.earlier h.allowed h.free hm h.value hy' hz' syz iyz)

theorem Earlier.tripleBound [Infinite α] (he : Earlier α M)
    (hl : Low α M (M+1)) (ht : SmallTools α M (M+1)) : TripleBound α M := by
  intro K b ha hc hb hm hu hw x y z hx hy hz xy xz yz bx by' bz dx dy dz ixy ixz iyz
  by_contra hne
  have only : ∀ t ∈ verts K, 0 < b t → t = x ∨ t = y ∨ t = z := by
    intro t ht bt
    by_contra! hn
    have hs : ({t,x,y,z} : Finset α) ⊆ verts K := by simp [Finset.insert_subset_iff,ht,hx,hy,hz]
    have hsum : (∑ i ∈ ({t,x,y,z} : Finset α), b i) ≤ weight K b :=
      Finset.sum_le_sum_of_subset hs
    rw [Finset.sum_insert (by simp [hn.1,hn.2.1,hn.2.2]),
      Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz] at hsum
    omega
  have hf := TerminalInheritance.star_free ht.inheritTerm he ha hc hb (by omega) (by omega) hu hx bx
    (by
      intro t ht bt
      rcases only t ht bt with rfl|rfl|rfl <;> assumption)
    (by
      intro t ht bt
      rcases only t ht bt with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ixy
      exact Or.inr ixz)
  rw [Excess_eq,hc.ncomp_eq_one ha.inA,hw] at hu
  have h : TripleSetup K M := ⟨he,hl,ht,ha,hf,hm,by omega,hne⟩
  exact h.impossible hx hy hz xy xz yz dx dy dz ixy ixz iyz

end PA757
