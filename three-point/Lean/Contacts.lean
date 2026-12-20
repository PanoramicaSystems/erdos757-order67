import OPL.Liu757.Blocks

/-!
# Two helpful points for the two links through a removed vertex

For a fixed end and a fixed interior contact on one link, there is a
single base edge containing every bad interior contact on the other link.
This lets us test one table per row and end. The rest of the argument
uses the sizes and linearity of the triples.
-/

namespace Descent

open Liu757 OpenProblemsLab.HY

/-- With label `l` already chosen, three further points suffice to cover
the base and to hit the two pairs. -/
def Helpful (g : Fin 9 → ℕ) (t : Fin 3) (E J : Finset ℕ) (l : ℕ) : Prop :=
  l ∈ (verts (Block.edges g t) ∪ E ∪ J) ∧ l ∉ Block.inside g ∧
  ∃ T : Finset ℕ, T.card ≤ 3 ∧ IsTransversal (Block.edges g t) (insert l T) ∧
    (E ∩ insert l T).Nonempty ∧ (J ∩ insert l T).Nonempty

namespace Contacts

private def ends : Finset (Fin 9) := {1,2}

/-- Explicit three-point witnesses. Label 0 is the ninth point. -/
private def triples (t : Fin 3) (h : Fin 9) : Family (Fin 9) :=
  match t with
  | 0 => if h = 1 then
           {{3,4,8},{3,6,0},{3,7,8},{3,8,0},{4,5,6},{5,6,7},{5,6,0},{5,7,8}}
         else
           {{3,4,5},{3,6,0},{3,7,8},{4,5,6},{4,5,7},{4,6,8},{4,7,0}}
  | 1 => if h = 1 then
           {{3,4,0},{3,6,7},{3,8,0},{4,5,7},{5,6,0},{5,7,8}}
         else
           {{3,5,8},{3,6,7},{3,8,0},{4,5,7},{4,6,8},{4,7,0}}
  | 2 => if h = 1 then
           {{3,4,8},{3,6,8},{3,8,0},{4,5,0},{4,6,7},{5,6,8},{7,8,0}}
         else
           {{3,4,8},{3,5,0},{3,6,7},{4,5,8},{4,7,8},{5,6,8},{7,8,0}}

section
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

private theorem ends_ok : ∀ t, ∀ h ∈ ends,
    h ∈ verts (Block.base t) ∧ h ∉ Block.interior := by
  decide +kernel

private theorem sound : ∀ t, ∀ h ∈ ends, ∀ T ∈ triples t h,
    T.card = 3 ∧ ∀ f ∈ Block.base t, (f ∩ insert h T).Nonempty := by
  decide +kernel

private theorem obstruction : ∀ t, ∀ h ∈ ends, ∀ i ∈ Block.interior,
    ∃ f ∈ Block.base t, ∀ j ∈ Block.interior, j ∈ f ∨
      ∃ T ∈ triples t h, i ∈ T ∧ j ∈ T := by
  decide +kernel

end

variable {H : Family ℕ} {g : Fin 9 → ℕ} {t : Fin 3} {E J : Finset ℕ} {y l : ℕ}

private theorem pair_card (hQ : InQ H) (hE : insert y E ∈ H) (he : y ∉ E) :
    E.card = 2 := by
  have h := hQ.l3.card3 _ hE
  rw [Finset.card_insert_of_notMem he] at h
  exact Nat.succ.inj h

private theorem swap (h : Helpful g t J E l) : Helpful g t E J l := by
  obtain ⟨hl,hi,T,hc,hT,hJ,hE⟩ := h
  exact ⟨by rw [Finset.union_right_comm]; exact hl,hi,T,hc,hT,hE,hJ⟩

/-- If one link hits the interior, every exterior point of the opposite
link can be used together with the ordinary single prescription. -/
private theorem exterior (hg : Function.Injective g) (hb : Block.edges g t ⊆ H)
    (hit : ¬ Disjoint J (Block.inside g)) (hl : l ∈ E) (ho : l ∉ Block.inside g) :
    Helpful g t E J l := by
  obtain ⟨x,hx,hi⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨T,hxT,hc,hT⟩ := (Block.removable hg hb).prescribe x hi
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hl), ho, T, hc,
    ?_, ⟨l,Finset.mem_inter.mpr ⟨hl,Finset.mem_insert_self ..⟩⟩,
    ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_insert_of_mem hxT⟩⟩⟩
  intro f hf
  obtain ⟨a,ha⟩ := hT f hf
  obtain ⟨haf,haT⟩ := Finset.mem_inter.mp ha
  exact ⟨a,Finset.mem_inter.mpr ⟨haf, Finset.mem_insert_of_mem haT⟩⟩

/-- An entirely interior pair cannot lie in a single base edge. Choose
its contact outside the obstruction edge, so the given end suffices. -/
private theorem interior (hQ : InQ H) (hg : Function.Injective g)
    (hb : Block.edges g t ⊆ H) (hy : y ∉ verts (Block.edges g t))
    (hE : insert y E ∈ H) (he : y ∉ E)
    (hsub : E ⊆ Block.inside g) (hit : ¬ Disjoint J (Block.inside g))
    (h : Fin 9) (hh : h ∈ ends) : Helpful g t E J (g h) := by
  obtain ⟨x,hx,hi⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨i,hindex,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨f,hf,hbad⟩ := obstruction t h hh i hindex
  have hbase : f.image g ∈ Block.edges g t :=
    Finset.mem_image_of_mem (Finset.image g) hf
  have hne : insert y E ≠ f.image g := by
    intro e
    exact hy (subset_verts hbase (e ▸ Finset.mem_insert_self y E))
  have hn : ¬ E ⊆ f.image g := by
    intro hs
    have hc := Finset.card_le_card (Finset.subset_inter (Finset.subset_insert y E) hs)
    have hl := hQ.l3.linear _ hE _ (hb hbase) hne
    rw [pair_card hQ hE he] at hc
    exact absurd (hc.trans hl) (by decide)
  obtain ⟨z,hz,hzf⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hsub hz)
  obtain ⟨T,hT,hiT,hjT⟩ := (hbad j hj).resolve_left
    (fun hjf => hzf (Finset.mem_image_of_mem g hjf))
  obtain ⟨hc,ht⟩ := sound t h hh T hT
  obtain ⟨hv,ho⟩ := ends_ok t h hh
  obtain ⟨p,hp,hhp⟩ := mem_verts.mp hv
  have hgh : g h ∈ verts (Block.edges g t) :=
    mem_verts.mpr ⟨p.image g, Finset.mem_image_of_mem (Finset.image g) hp,
      Finset.mem_image_of_mem g hhp⟩
  have hgo : g h ∉ Block.inside g := by
    intro hm
    obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp hm
    exact ho (hg heq ▸ ha)
  refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hgh), hgo,
    T.image g, ((Finset.card_image_of_injective _ hg).trans hc).le, ?_,
    ⟨g j, Finset.mem_inter.mpr ⟨hz, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hjT)⟩⟩,
    ⟨g i, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hiT)⟩⟩⟩
  intro e hmem
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨a,ha⟩ := ht q hq
  obtain ⟨haq,haT⟩ := Finset.mem_inter.mp ha
  rw [← Finset.image_insert]
  exact ⟨g a,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem g haq, Finset.mem_image_of_mem g haT⟩⟩

/-- When both links meet the interior, an entirely interior pair
gives both ends. In the remaining case use distinct exterior points. -/
private theorem both (hQ : InQ H) (hg : Function.Injective g)
    (hb : Block.edges g t ⊆ H) (hy : y ∉ verts (Block.edges g t))
    (hE : insert y E ∈ H) (hJ : insert y J ∈ H) (hne : E ≠ J)
    (he : y ∉ E) (hj : y ∉ J)
    (hitE : ¬ Disjoint E (Block.inside g)) (hitJ : ¬ Disjoint J (Block.inside g)) :
    ∃ l₁ l₂ : ℕ, l₁ ≠ l₂ ∧ Helpful g t E J l₁ ∧ Helpful g t E J l₂ := by
  by_cases hsub : E ⊆ Block.inside g
  · have ha := interior hQ hg hb hy hE he hsub hitJ
    exact ⟨g 1,g 2, hg.ne (by decide), ha 1 (by decide), ha 2 (by decide)⟩
  by_cases hsub' : J ⊆ Block.inside g
  · have ha := interior hQ hg hb hy hJ hj hsub' hitE
    exact ⟨g 1,g 2, hg.ne (by decide), swap (ha 1 (by decide)), swap (ha 2 (by decide))⟩
  obtain ⟨x,hx,hxo⟩ := Finset.not_subset.mp hsub
  obtain ⟨z,hz,hzo⟩ := Finset.not_subset.mp hsub'
  refine ⟨x,z,?_,exterior hg hb hitJ hx hxo,swap (exterior hg hb hitE hz hzo)⟩
  rintro rfl
  have hedges : insert y E ≠ insert y J := by
    intro h
    apply hne
    have eq := congrArg (fun p : Finset ℕ => p.erase y) h
    simpa only [Finset.erase_insert he, Finset.erase_insert hj] using eq
  have hl := hQ.l3.linear _ hE _ hJ hedges
  have hxy : x = y := Finset.card_le_one_iff.mp hl
    (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hz⟩)
    (Finset.mem_inter.mpr ⟨Finset.mem_insert_self .., Finset.mem_insert_self ..⟩)
  exact he (hxy ▸ hx)

end Contacts

open Contacts in
/-- If at least one of the two links meets the interior of a Liu block,
two distinct exterior labels permit completion with three further points. -/
theorem two_contacts {H : Family ℕ} (hQ : InQ H)
    {g : Fin 9 → ℕ} (hg : Function.Injective g) {t : Fin 3}
    (hb : Block.edges g t ⊆ H) {y : ℕ} (hy : y ∉ verts (Block.edges g t))
    {E J : Finset ℕ} (hE : insert y E ∈ H) (hJ : insert y J ∈ H)
    (hne : E ≠ J) (he : y ∉ E) (hj : y ∉ J)
    (hit : ¬ Disjoint (E ∪ J) (Block.inside g)) :
    ∃ l₁ l₂ : ℕ, l₁ ≠ l₂ ∧ Helpful g t E J l₁ ∧ Helpful g t E J l₂ := by
  by_cases h₁ : Disjoint E (Block.inside g)
  · have h₂ : ¬ Disjoint J (Block.inside g) :=
      fun h => hit (Finset.disjoint_union_left.mpr ⟨h₁,h⟩)
    obtain ⟨x,z,hxz,hEq⟩ := Finset.card_eq_two.mp (pair_card hQ hE he)
    have ha (a : ℕ) (ha : a ∈ E) := exterior hg hb h₂ ha (Finset.disjoint_left.mp h₁ ha)
    exact ⟨x,z,hxz,ha x (by simp [hEq]),ha z (by simp [hEq])⟩
  by_cases h₂ : Disjoint J (Block.inside g)
  · obtain ⟨x,z,hxz,hEq⟩ := Finset.card_eq_two.mp (pair_card hQ hJ hj)
    have ha (a : ℕ) (ha : a ∈ J) := swap (exterior hg hb h₁ ha (Finset.disjoint_left.mp h₂ ha))
    exact ⟨x,z,hxz,ha x (by simp [hEq]),ha z (by simp [hEq])⟩
  exact both hQ hg hb hy hE hJ hne he hj h₁ h₂

end Descent
