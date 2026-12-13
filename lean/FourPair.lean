module

public import FourParts

/-!
Pan Arabica Systems, private, 12 December 2026.
Taking two optimal transversals which also handle the other links of the
cubic point. Only one non-root terminal of the first link is needed.
-/

@[expose] public section
open E757
namespace PA757.Four
variable {α : Type*} [DecidableEq α] {C D B : System α}
    {q p i j a b t y z : α} {M : ℕ}

structure LeafSide (C : System α) (q i j : α) (M : ℕ) : Prop where
  side : LowSide C M (M+1)
  support : ({q,i,j} : Finset α) ∈ C
  leaf : deg C q = 1
  dl : deg C i ≤ 2
  dr : deg C j ≤ 2

structure Terminal (C : System α) (q i j t : α) : Prop where
  present : t ∈ verts C
  different : t ≠ q
  low : deg C t ≤ 2
  limited : t = i ∨ t = j → deg C t ≤ 1

/-- The two sides choose complementary corners while hitting t and y. -/
def Selection (D B : System α) (i j a b t y : α) : Prop :=
  ∃ T S, IsTauSet D T ∧ IsTauSet B S ∧
    ((i ∈ T ∧ b ∈ S) ∨ (j ∈ T ∧ a ∈ S)) ∧ t ∈ T ∪ S ∧ y ∈ T ∪ S

theorem Selection.swap (h : Selection D B i j a b t y) : Selection B D a b i j t y := by
  obtain ⟨T,S,hT,hS,hc,ht,hy⟩ := h
  exact ⟨S,T,hS,hT,by tauto,by rw [Finset.union_comm]; exact ht,
    by rw [Finset.union_comm]; exact hy⟩

theorem Selection.reverse (h : Selection D B i j a b t y) : Selection D B i j a b y t := by
  obtain ⟨T,S,hT,hS,hc,ht,hy⟩ := h
  exact ⟨T,S,hT,hS,hc,hy,ht⟩

namespace LeafSide
variable (h : LeafSide D q i j M) (g : LeafSide B p a b M)
include h

theorem available (ht : t ∈ verts D) : Available D t := by
  have hh := h.side
  exact hh.earlier.available_of_U hh.allowed hh.free (by have := hh.order; omega)
    (by have := hh.value; omega) ht

theorem through {T : Finset α} (ht : IsTauSet D T) :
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

theorem both (ht : Terminal D q i j t) (hu : U D ≤ 1) :
    CanPrescribe D {i,t} ∧ CanPrescribe D {j,t} := by
  have hn : D.card ≠ 1 := by
    intro he
    obtain ⟨e,eq⟩ := Finset.card_eq_one.mp he
    have heD : e ∈ D := by rw [eq]; simp
    have hv : U D = 2 := eq.symm ▸ U_singleton (h.side.allowed.inA.1.card3 _ heD)
    omega
  obtain ⟨qi,qj,-⟩ := triple_ne h.side.allowed.inA.1 h.support
  have nt : t ∉ ({q,i,j} : Finset α) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro he
    have hd := ht.limited (he.resolve_left ht.different)
    have dl := h.side.corner hn h.support (by simp) (by simp) qi h.leaf h.dl
    have dr := h.side.corner hn h.support (by simp) (by simp) qj h.leaf h.dr
    have := ht.different
    grind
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
    (hu : U D + U B ≤ 3) : Selection D B i j a b t y := by
  have hd := h.pick ht
  have hb := g.pick hy
  have choices : (CanPrescribe D {i,t} ∧ CanPrescribe B {b,y}) ∨
      (CanPrescribe D {j,t} ∧ CanPrescribe B {a,y}) := by
    by_cases hn : U D ≤ 1
    · have := h.both ht hn
      tauto
    · have := g.both hy (by omega)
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


private theorem serve_one [Infinite α] (hu : U D + U B ≤ 3)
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
      exact (h.side.earlier.noFork h.side.allowed h.side.free h.side.value
        (by have := h.side.order; omega)
        ⟨ht.present,hy.present,hz.present,ht.low,hy.low,hz.low,
          hv.ne_of_incomp hy',hv.ne_of_incomp hz',yz,hn,hy',hz'⟩).elim
    · exact .inr (h.different_sides g ht hz hu)
  · exact .inl (h.different_sides g ht hy hu)

theorem serve [Infinite α] (hu : U D + U B ≤ 3)
    (ht : Terminal D q i j t ∨ Terminal B p a b t)
    (hy : Terminal D q i j y ∨ Terminal B p a b y)
    (hz : Terminal D q i j z ∨ Terminal B p a b z)
    (yz : y ≠ z) (hd : ¬ (adjGraph D).Adj y z) (hb : ¬ (adjGraph B).Adj y z) :
    Selection D B i j a b t y ∨ Selection D B i j a b t z := by
  rcases ht with ht|ht
  · exact h.serve_one g hu ht hy hz yz hd
  · exact (g.serve_one h (by omega) ht hy.symm hz.symm yz hb).imp Selection.swap Selection.swap

end LeafSide
end PA757.Four
