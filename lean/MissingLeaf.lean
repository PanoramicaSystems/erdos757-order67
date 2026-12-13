import MovedFour
/- Strictness with a ten-point component after replacing one point of a triple.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}

namespace MovedFour
variable (h : MovedFour H K R L u v w i a j b p q M)
include h
theorem strict (s : Sides L A B) (r : RowPair B) (t : Vector B 10 7 4)
    (leaf : deg B x = 1)
    (ex : x ∉ verts R ∨ x ∈ ({i,a,j,b}:link) ∨ ¬ Eligible K x) :
    J K ≤ J A + J B := by
  obtain ⟨T,ht,sz⟩ := best K
  let X := T ∩ verts R
  have packed : Pack L X := h.edit.packed (ht.restrict h.arm.cut.sub.1)
  have leg := (packed.restrict s.sub).le
  by_cases keep : T ⊆ verts R
  · have eq : X = T := Finset.inter_eq_left.mpr keep
    rw [← sz,← eq]
    exact packed.le.trans s.j
  obtain ⟨z,zt,zr⟩ := Finset.not_subset.mp keep
  have ze : z ∈ ({u,v,w}:link) := h.arm.gone ▸ Finset.mem_sdiff.mpr ⟨ht.sub zt,zr⟩
  have miss : x ∉ X := by
    intro hx
    obtain ⟨xt,xr⟩ := Finset.mem_inter.mp hx
    rcases ex with no|ix|no
    · exact no xr
    · rw [← h.arm.ends] at ix
      have n := h.arm.shed.common ix _ ht
      have xz : x = z := Finset.card_le_one.mp n _
        (Finset.mem_inter.mpr ⟨xt,Finset.mem_insert_self _ _⟩) _
        (Finset.mem_inter.mpr ⟨zt,Finset.mem_insert_of_mem ze⟩)
      exact zr (xz ▸ xr)
    exact no (ht.yes _ xt)
  have uniq := (h.base.i.leaves _ r.a r.c (.inl t)).2
  have sub : X ⊆ verts A := by
    intro y hy
    rcases s.either (packed.sub hy) with ha|hb
    · exact ha
    have eq := uniq x leaf y ((packed.yes _ hy).restrict s.rev.sub hb)
    exact (miss (eq ▸ hy)).elim
  rw [Finset.inter_eq_left.mpr sub] at leg
  have n : T \ verts R ⊆ T ∩ ({u,v,w}:link) := by
    intro y hy
    obtain ⟨ty,ny⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_inter.mpr ⟨ty,by rw [← h.arm.gone];exact Finset.mem_sdiff.mpr ⟨ht.sub ty,ny⟩⟩
  have := (Finset.card_le_card n).trans (Narrow.edge h.arm.arms.edge (Finset.Subset.refl _) _ ht)
  have : (T \ verts R).card + X.card = T.card := Finset.card_sdiff_add_card_inter _ _
  have := uniq.max leaf
  omega

theorem ineligible (side : Divided R L D B {i,a,j,b} i j p q (remark K R 0))
    (hx : x ∈ ({i,a,j,b}:link)) (bx : x ∈ verts B) (share : Share B p x) :
    ¬ Eligible K p := by
  intro elig
  have p0 := side.outside
  obtain ⟨f,hf,pf,xf⟩ := share
  have ff := side.b_sub hf
  have live := h.arm.cut.sub.1 ff
  have old := h.arm.cut.sub.1 side.old
  have ne : ({i,j,p}:link) ≠ f := fun eq => Finset.disjoint_left.mp side.disjoint side.iq
    (mem_verts_of_mem hf (by rw [← eq];simp))
  have xp : x ≠ p := fun eq => p0 (eq ▸ hx)
  have aux := elig.opp _ old _ live ne (by simp) pf
  have out : p ∉ ({u,v,w}:link) := by
    rw [← h.arm.gone]
    exact fun hh => (Finset.mem_sdiff.mp hh).2 side.inR
  have ix : x ≠ i := fun eq => Finset.disjoint_left.mp side.disjoint (eq.symm ▸ side.iq) bx
  have jx : x ≠ j := fun eq => Finset.disjoint_left.mp side.disjoint (eq.symm ▸ side.jq) bx
  simp only [Finset.mem_insert,Finset.mem_singleton,ix,jx,false_or] at hx
  rcases hx with rfl|rfl
  · have vi := h.arm.cut.edges.2.1
    have vp := aux i (by simp) side.ne.2.1 _ xf xp v
      ⟨_,vi,by simp,by simp⟩ ⟨_,vi,by simp,by simp⟩
    exact out (by rw [← vp];simp)
  have wj := h.arm.cut.edges.2.2
  have wp := aux j (by simp) side.ne.2.2 _ xf xp w
    ⟨_,wj,by simp,by simp⟩ ⟨_,wj,by simp,by simp⟩
  exact out (by rw [← wp];simp)
end MovedFour
#print axioms MovedFour.strict
#print axioms MovedFour.ineligible
end PA757.Review.Psi
