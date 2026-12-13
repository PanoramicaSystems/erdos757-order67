import BlockCost
/- Adapt the purely structural part of FourReplace to a ColdSet, without
   any assumption on U. A repeated mark can be dropped after replacement.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {R L : sys} {I T : link} {i j p q x : ℝ} {b : ℝ → ℕ}
theorem ColdSet.exclude (r : ColdSet R b I) (ht : IsTransversal R T)
    (hc : T.card ≤ tau R) (hx : x ∈ I) (hxt : x ∈ T) : False :=
  r.cold x hx ⟨T,⟨ht,le_antisymm hc (tau_le_card ht)⟩,hxt⟩

structure Change (R L : sys) (I : link) (i j p q : ℝ) (b : ℝ → ℕ) : Prop where
  residue : ColdSet R b I
  left : i ∈ I
  right : j ∈ I
  old : ({i,j,p} : link) ∈ R
  fresh : q ∉ verts R
  eq : L = insert {i,j,q} (R.erase {i,j,p})

namespace Change
variable (h : Change R L I i j p q b)
include h

theorem inR : p ∈ verts R := mem_verts_of_mem h.old (by simp)

theorem edge : ({i,j,q} : link) ∈ L := h.eq.symm ▸ Finset.mem_insert_self _ _

theorem ne : i ≠ j ∧ i ≠ p ∧ j ≠ p := triple_ne h.residue.a.inA.1 h.old

theorem away {x : ℝ} (hx : x ∈ I) : q ≠ x :=
  fun he => h.fresh (he.symm ▸ h.residue.sub hx)

theorem different : p ≠ q := fun he => h.fresh (he ▸ h.inR)

theorem base : R.erase {i,j,p} ⊆ L := h.eq.symm ▸ Finset.subset_insert _ _

theorem survives {e : link} (he : e ∈ R) (hn : e ≠ {i,j,p}) : e ∈ L :=
  h.base (Finset.mem_erase.mpr ⟨hn,he⟩)

theorem fromR {e : link} (he : e ∈ L)
    (hn : e ≠ {i,j,q}) : e ∈ R.erase {i,j,p} := by
  rw [h.eq] at he
  exact (Finset.mem_insert.mp he).resolve_left hn

theorem forced (ht : IsTauSet R T) : p ∈ T := by
  obtain ⟨x,hx⟩ := ht.1 _ h.old
  obtain ⟨he,hxt⟩ := Finset.mem_inter.mp hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with he|he|he
  · exact (h.residue.cold i h.left ⟨T,ht,he ▸ hxt⟩).elim
  · exact (h.residue.cold j h.right ⟨T,ht,he ▸ hxt⟩).elim
  · exact he ▸ hxt

theorem outside : p ∉ I := by
  obtain ⟨T,ht,_⟩ := exists_tauSet h.residue.a.inA.edges_nonempty
  exact fun hp => h.residue.cold p hp ⟨T,ht,h.forced ht⟩

theorem held (ht : IsTransversal (R.erase {i,j,p}) T) : tau R ≤ T.card := by
  by_contra! hn
  have hc : IsTransversal R (insert i T) := by
    intro e he
    by_cases eq : e = {i,j,p}
    · exact ⟨i,Finset.mem_inter.mpr ⟨by simp [eq],by simp⟩⟩
    exact isTransversal_mono (Finset.subset_insert _ _) ht e (Finset.mem_erase.mpr ⟨eq,he⟩)
  exact h.residue.exclude hc ((Finset.card_insert_le _ _).trans hn) h.left (by simp)

theorem third : p ∈ verts (R.erase {i,j,p}) := by
  by_contra hn
  obtain ⟨T,ht,-⟩ := exists_tauSet h.residue.a.inA.edges_nonempty
  have hτ := ht.2
  have he := Finset.card_erase_add_one (h.forced ht)
  have hc : IsTransversal (R.erase {i,j,p}) (T.erase p) := by
    intro e hm
    obtain ⟨x,hx⟩ := ht.1 e (Finset.mem_of_mem_erase hm)
    obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
    have hxp : x ≠ p := fun eq => hn (eq ▸ mem_verts_of_mem hm hxe)
    exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_erase.mpr ⟨hxp,hxt⟩⟩⟩
  have := h.held hc
  omega

theorem core (ht : IsTransversal L T) :
    IsTransversal (R.erase {i,j,p}) (T.erase q) := by
  intro e he
  obtain ⟨x,hx⟩ := ht e (h.base he)
  obtain ⟨hxe,hxt⟩ := Finset.mem_inter.mp hx
  have hxq : x ≠ q := fun eq => h.fresh (eq ▸ mem_verts_of_mem (Finset.mem_of_mem_erase he) hxe)
  exact ⟨x,Finset.mem_inter.mpr ⟨hxe,Finset.mem_erase.mpr ⟨hxq,hxt⟩⟩⟩

theorem off : q ∉ verts (R.erase {i,j,p}) :=
  fun hq => h.fresh (verts_mono (Finset.erase_subset _ _) hq)

theorem new : ({i,j,q} : link) ∉ R.erase {i,j,p} := fresh_notMem h.off (by simp)

theorem leaf : deg L q = 1 := h.eq.symm ▸ deg_fresh_leaf h.off (by simp)

theorem allowed : Allowed L := by
  rw [h.eq]
  apply PA757.Four.Replacement.leaf_allowed (h.residue.a.mono (Finset.erase_subset _ _))
    h.off (h.away h.left).symm (h.away h.right).symm h.ne.1
  · intro hadj
    obtain ⟨_,e,he,hie,hje⟩ := adj_iff_incident.mp hadj
    obtain ⟨hne,he'⟩ := Finset.mem_erase.mp he
    exact hne (eq_of_two_common h.residue.a.inA.1 he' h.old h.ne.1 hie hje
      (by simp) (by simp))
  · exact (deg_mono (Finset.erase_subset _ _) i).trans (h.residue.low i h.left)
  · exact (deg_mono (Finset.erase_subset _ _) j).trans (h.residue.low j h.right)

theorem tau_eq : tau L = tau R + 1 := by
  apply le_antisymm
  · obtain ⟨P,hp,-⟩ := exists_tauSet h.residue.a.inA.edges_nonempty
    have ht : IsTransversal L (insert q P) := by
      intro e he
      by_cases eq : e = {i,j,q}
      · exact ⟨q,Finset.mem_inter.mpr ⟨by simp [eq],by simp⟩⟩
      exact isTransversal_mono (Finset.subset_insert _ _) hp.1 _
        (Finset.mem_of_mem_erase (h.fromR he eq))
    rw [←hp.2]
    exact (tau_le_card ht).trans (Finset.card_insert_le _ _)
  obtain ⟨T,ht,-⟩ := exists_tauSet h.allowed.inA.edges_nonempty
  have h0 := ht.2
  by_cases hq : q ∈ T
  · have hc := h.held (h.core ht.1)
    have := Finset.card_erase_add_one hq
    omega
  obtain ⟨x,hx⟩ := ht.1 _ h.edge
  obtain ⟨he,hxt⟩ := Finset.mem_inter.mp hx
  have hi : x ∈ ({i,j} : link) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he ⊢
    grind
  have ht' : IsTransversal R T := by
    intro e hem
    by_cases eq : e = {i,j,p}
    · exact ⟨x,Finset.mem_inter.mpr ⟨by simp only [eq,Finset.mem_insert,Finset.mem_singleton]
                                      at hi ⊢; tauto,hxt⟩⟩
    exact ht.1 _ (h.survives hem eq)
  by_contra! hn
  have hm : x ∈ I := (show ({i,j} : link) ⊆ I from
    Finset.insert_subset_iff.mpr ⟨h.left,Finset.singleton_subset_iff.mpr h.right⟩) hi
  exact h.residue.exclude ht' (by omega) hm hxt

theorem cannot (ht : IsTauSet L T) (hp : p ∈ T) (hq : q ∈ T)
    (hx : x ∈ I) (htx : x ∈ T) : False := by
  have hc : IsTransversal R (T.erase q) := by
    intro e he
    by_cases eq : e = {i,j,p}
    · exact ⟨p,Finset.mem_inter.mpr ⟨by simp [eq],Finset.mem_erase.mpr ⟨h.different,hp⟩⟩⟩
    exact h.core ht.1 _ (Finset.mem_erase.mpr ⟨eq,he⟩)
  have hτ := h.tau_eq
  have h₁ := ht.2
  have h₂ := Finset.card_erase_add_one hq
  exact h.residue.exclude hc (by omega) hx (Finset.mem_erase.mpr ⟨(h.away hx).symm,htx⟩)

theorem kept : verts R ⊆ verts L := by
  intro x hx
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  by_cases eq : e = {i,j,p}
  · rw [eq] at hxe
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxe
    rcases hxe with hx|hx|hx
    · exact mem_verts_of_mem h.edge (by simp [hx])
    · exact mem_verts_of_mem h.edge (by simp [hx])
    · exact hx.symm ▸ verts_mono h.base h.third
  exact mem_verts_of_mem (h.survives he eq) hxe

theorem verts_eq : verts L = insert q (verts R) := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
    by_cases eq : e = {i,j,q}
    · rw [eq] at hxe
      simp only [Finset.mem_insert,Finset.mem_singleton] at hxe
      rcases hxe with hx|hx|hx
      · exact Finset.mem_insert_of_mem (hx.symm ▸ h.residue.sub h.left)
      · exact Finset.mem_insert_of_mem (hx.symm ▸ h.residue.sub h.right)
      · simp [hx]
    exact Finset.mem_insert_of_mem (mem_verts_of_mem
      (Finset.mem_of_mem_erase (h.fromR he eq)) hxe)
  · exact Finset.insert_subset_iff.mpr ⟨mem_verts_of_mem h.edge (by simp),h.kept⟩

theorem card : L.card = R.card := by
  rw [h.eq,Finset.card_insert_of_notMem h.new,Finset.card_erase_add_one h.old]

theorem sub : insert p I ⊆ verts L :=
  Finset.insert_subset_iff.mpr ⟨h.kept h.inR,h.residue.sub.trans h.kept⟩

theorem low : ∀ x ∈ insert p I, deg L x ≤ 2 := by
  intro x hx
  rw [h.eq,deg_insert_fresh h.new]
  have di := deg_erase_add_one h.old (show i ∈ _ by simp)
  have dj := deg_erase_add_one h.old (show j ∈ _ by simp)
  have dp := deg_erase_add_one h.old (show p ∈ _ by simp)
  have hq := h.different
  obtain ⟨ij,ip,jp⟩ := h.ne
  rcases Finset.mem_insert.mp hx with hx|hx
  · rw [hx,ite_eq_right (by simp [ip.symm,jp.symm,hq])]
    have := h.residue.a.subcubic p
    omega
  have hd := h.residue.low x hx
  split
  next hm =>
    have hqx := h.away hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    grind
  next => simpa using (deg_mono (Finset.erase_subset _ R) x).trans hd

theorem sufficient : Sufficient L (pins (insert p I)) := by
  refine ⟨fun x hx => pins_zero.mpr (fun hx' => hx (h.sub hx')),?_⟩
  intro A ha hn
  by_cases he : ({i,j,q} : link) ∈ A
  · exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr
      ⟨mem_verts_of_mem he (by simp),.inl (pins_pos.mpr (Finset.mem_insert_of_mem h.left))⟩,
      j,Finset.mem_filter.mpr
      ⟨mem_verts_of_mem he (by simp),.inl (pins_pos.mpr (Finset.mem_insert_of_mem h.right))⟩,
      h.ne.1⟩
  have hs : A ⊆ R := by
    intro e hA
    exact Finset.mem_of_mem_erase (h.fromR (ha hA) (fun eq => he (eq ▸ hA)))
  apply (h.residue.s.2 A hs hn).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxa,hx'⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxa,?_⟩
  rcases hx' with hm|hm
  · exact .inl (pins_pos.mpr (Finset.mem_insert_of_mem (h.residue.pos x hm)))
  obtain ⟨e,he',hxe⟩ := in_verts_iff.mp hm
  by_cases eq : e = {i,j,p}
  · rw [eq] at hxe
    have hp : ({i,j,p} : link) ⊆ insert p I :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem h.left,
        Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem h.right,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩⟩
    exact .inl (pins_pos.mpr (hp hxe))
  obtain ⟨heR,heA⟩ := Finset.mem_sdiff.mp he'
  exact .inr (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨h.survives heR eq,heA⟩) hxe)

theorem weight_eq : weight L (pins (insert p I)) = I.card + 1 := by
  rw [pins_card,Finset.inter_eq_right.mpr h.sub,Finset.card_insert_of_notMem h.outside]

theorem low_marks : LowMarks L (pins (insert p I)) :=
  fun x _ hx => h.low x (pins_pos.mp hx)

end Change
#print axioms Change.sufficient
#print axioms Change.tau_eq
end PA757.Review.Psi
