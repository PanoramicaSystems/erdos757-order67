import BothFirm
/- Corner selection adapted from FourPair, with the medium leaf and point-plus-pair bounds.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q r s i j x y z t u w l : ℝ}
structure FirmLeaf (C : sys) (q i j : ℝ) : Prop where
  side : Firm C
  support : ({q,i,j} : link) ∈ C
  leaf : deg C q = 1
  dl : deg C i ≤ 2
  dr : deg C j ≤ 2

namespace FirmLeaf
variable (h : FirmLeaf D q i j) (g : FirmLeaf B p a b)
include h

theorem available (ht : t ∈ verts D) : Available D t := by
  exact h.side.avail t ht

theorem through {T : link} (ht : IsTauSet D T) :
    ∃ S, IsTauSet D S ∧ (i ∈ S ∨ j ∈ S) ∧ ∀ x ∈ T, x ≠ q → x ∈ S := by
  by_cases hc : i ∈ T ∨ j ∈ T
  · exact ⟨T,ht,hc,fun _ hx _ => hx⟩
  have hq : q ∈ T := by
    obtain ⟨x,hx⟩ := ht.1 _ h.support
    obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxe
    rcases hxe with hx|hx|hx
    · exact hx ▸ hxt
    · exact (hc (.inl (hx ▸ hxt))).elim
    · exact (hc (.inr (hx ▸ hxt))).elim
  let S := insert i (T.erase q)
  have keep : ∀ x ∈ T, x ≠ q → x ∈ S := fun _ hx hne =>
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne,hx⟩)
  have hs : IsTransversal D S := by
    intro e he
    by_cases hqe : q ∈ e
    · rw [leaf_only h.leaf h.support (by simp) he hqe]
      exact ⟨i,Finset.mem_inter.mpr ⟨by simp,by simp [S]⟩⟩
    obtain ⟨x,hx⟩ := ht.1 e he
    obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨hxe,keep x hxt (fun eq => hqe (eq ▸ hxe))⟩⟩
  have hcs : S.card ≤ tau D :=
    (Finset.card_insert_le i _).trans (le_of_eq ((Finset.card_erase_add_one hq).trans ht.2))
  exact ⟨S,⟨hs,le_antisymm hcs (tau_le_card hs)⟩,.inl (by simp [S]),keep⟩

theorem both (ht : Terminal D q i j t) (hn : D.card ≠ 1) :
    CanPrescribe D {i,t} ∧ CanPrescribe D {j,t} := by
  obtain ⟨qi,qj,-⟩ := triple_ne h.side.allowed.inA.1 h.support
  have nt : t ∉ ({q,i,j} : link) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro he
    have hd := ht.limited (he.resolve_left ht.different)
    have dl := h.side.corner hn h.support (by simp) (by simp) qi h.leaf h.dl
    have dr := h.side.corner hn h.support (by simp) (by simp) qj h.leaf h.dr
    rcases he.resolve_left ht.different with rfl|rfl <;> omega
  exact ⟨prescribe_pair_iff.mpr (h.side.outside hn h.support (by simp) (by simp)
    qi h.leaf h.dl ht.present ht.low nt),prescribe_pair_iff.mpr (h.side.outside hn
    h.support (by simp) (by simp) qj h.leaf h.dr ht.present ht.low nt)⟩


theorem pick (ht : Terminal D q i j t) :
    CanPrescribe D {i,t} ∨ CanPrescribe D {j,t} := by
  obtain ⟨T,hT,ht'⟩ := h.available ht.present
  obtain ⟨S,hS,hc,hkeep⟩ := h.through hT
  have hsub := Finset.singleton_subset_iff.mpr (hkeep t ht' ht.different)
  exact hc.imp (fun hi => ⟨S,hS,Finset.insert_subset_iff.mpr ⟨hi,hsub⟩⟩)
    (fun hj => ⟨S,hS,Finset.insert_subset_iff.mpr ⟨hj,hsub⟩⟩)

include g

theorem different_sides (ht : Terminal D q i j t) (hy : Terminal B p a b y)
    (hu : D.card ≠ 1 ∨ B.card ≠ 1) : Selection D B i j a b t y := by
  have hd := h.pick ht
  have hb := g.pick hy
  have choices : (CanPrescribe D {i,t} ∧ CanPrescribe B {b,y}) ∨
      (CanPrescribe D {j,t} ∧ CanPrescribe B {a,y}) := by
    by_cases hn : D.card ≠ 1
    · have := h.both ht hn
      tauto
    · have := g.both hy (hu.resolve_left hn)
      tauto
  rcases choices with ⟨⟨T,hT,hi⟩,⟨S,hS,hb'⟩⟩ | ⟨⟨T,hT,hj⟩,⟨S,hS,ha⟩⟩
  · exact ⟨T,S,hT,hS,.inl ⟨hi (by simp),hb' (by simp)⟩,Finset.mem_union_left _ (hi (by simp)),
      Finset.mem_union_right _ (hb' (by simp))⟩
  · exact ⟨T,S,hT,hS,.inr ⟨hj (by simp),ha (by simp)⟩,Finset.mem_union_left _ (hj (by simp)),
      Finset.mem_union_right _ (ha (by simp))⟩

theorem same_side (ht : Terminal D q i j t) (hy : Terminal D q i j y)
    (hp : CanPrescribe D {t,y}) : Selection D B i j a b t y := by
  obtain ⟨X,hX,hsub⟩ := hp
  obtain ⟨T,hT,hc,hkeep⟩ := h.through hX
  have htx := hkeep t (hsub (by simp)) ht.different
  have hyx := hkeep y (hsub (by simp)) hy.different
  rcases hc with hi|hj
  · obtain ⟨S,hS,hb⟩ := g.available (mem_verts_of_mem g.support (show b ∈ _ by simp))
    exact ⟨T,S,hT,hS,.inl ⟨hi,hb⟩,Finset.mem_union_left _ htx,Finset.mem_union_left _ hyx⟩
  · obtain ⟨S,hS,ha⟩ := g.available (mem_verts_of_mem g.support (show a ∈ _ by simp))
    exact ⟨T,S,hT,hS,.inr ⟨hj,ha⟩,Finset.mem_union_left _ htx,Finset.mem_union_left _ hyx⟩


private theorem serve_one (hu : D.card ≠ 1 ∨ B.card ≠ 1)
    (ht : Terminal D q i j t) (hy : Terminal D q i j y ∨ Terminal B p a b y)
    (hz : Terminal D q i j z ∨ Terminal B p a b z)
    (yz : y ≠ z) (hn : ¬ (adjGraph D).Adj y z) :
    Selection D B i j a b t y ∨ Selection D B i j a b t z := by
  rcases hy with hy|hy
  · rcases hz with hz|hz
    · by_cases hty : CanPrescribe D {t,y}
      · exact .inl (h.same_side g ht hy hty)
      by_cases htz : CanPrescribe D {t,z}
      · exact .inr (h.same_side g ht hz htz)
      have hy' : Incomp D t y := Classical.byContradiction (fun h => hty (prescribe_pair_iff.mpr h))
      have hz' : Incomp D t z := Classical.byContradiction (fun h => htz (prescribe_pair_iff.mpr h))
      have hv := h.available ht.present
      obtain ⟨_,ear,inp,rg⟩ := h.side.regular
      exact (rg.simple ear inp ⟨ht.present,hy.present,hz.present,ht.low,hy.low,hz.low,
          hv.ne_of_incomp hy',hv.ne_of_incomp hz',yz,hn,hy',hz'⟩).elim
    · exact .inr (h.different_sides g ht hz hu)
  · exact .inl (h.different_sides g ht hy hu)

theorem serve (hu : D.card ≠ 1 ∨ B.card ≠ 1)
    (ht : Terminal D q i j t ∨ Terminal B p a b t)
    (hy : Terminal D q i j y ∨ Terminal B p a b y)
    (hz : Terminal D q i j z ∨ Terminal B p a b z)
    (yz : y ≠ z) (hd : ¬ (adjGraph D).Adj y z) (hb : ¬ (adjGraph B).Adj y z) :
    Selection D B i j a b t y ∨ Selection D B i j a b t z := by
  rcases ht with ht|ht
  · exact h.serve_one g hu ht hy hz yz hd
  · exact (g.serve_one h hu.symm ht hy.symm hz.symm yz hb).imp Selection.swap Selection.swap

end FirmLeaf

#print axioms FirmLeaf.serve
end PA757.Review.Psi
