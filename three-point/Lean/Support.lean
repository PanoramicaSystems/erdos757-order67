import Shrink
import Links
import Attach

/-! Pin down the two helpful labels. A surviving leaf of G cannot be
incident to a removed edge. This applies both to v and to w. -/

namespace Descent.Window
open Liu757 OpenProblemsLab.HY
variable {H : Fam} (p : Window H)
variable {g : Fin 9 → ℕ} {t : Fin 3} {E J : Pts}

theorem res_sub : p.residual g ⊆ p.G :=
  (del_subset p.lower _).trans p.lower_sub

theorem rem_sub : p.remaining g ⊆ verts p.G :=
  Finset.sdiff_subset.trans p.ground_sub

theorem same_edge {x : ℕ} (hx : deg p.G x = 1) {e f : Pts}
    (he : e ∈ p.G) (hf : f ∈ p.G) (xe : x ∈ e) (xf : x ∈ f) : e = f :=
  Finset.card_le_one_iff.mp hx.le (Finset.mem_filter.mpr ⟨he,xe⟩)
    (Finset.mem_filter.mpr ⟨hf,xf⟩)

theorem outside_links (hb : Block.edges g t ⊆ p.lower)
    (hi : Inc p.lower (Block.inside g) = Block.edges g t)
    (hE : insert p.y E ∈ p.G) (hJ : insert p.y J ∈ p.G)
    {x : ℕ} (hx : deg p.G x = 1) (live : x ∈ verts (p.residual g)) :
    x ∉ (verts (Block.edges g t) ∪ E ∪ J) := by
  obtain ⟨f,hf,hx'⟩ := mem_verts.mp live
  obtain ⟨hf',hdis⟩ := mem_del.mp hf
  have yn : p.y ∉ f := Finset.disjoint_singleton_right.mp (mem_del.mp hf').2
  have un := fun {e : Pts} (he : e ∈ p.G) (xe : x ∈ e) =>
    p.same_edge hx he (p.res_sub hf) xe hx'
  intro hm
  simp only [Finset.mem_union] at hm
  rcases hm with (h|h)|h
  · obtain ⟨e,he,xe⟩ := mem_verts.mp h
    have eq := un (p.lower_sub (hb he)) xe
    rw [eq,← hi] at he
    exact (mem_inc.mp he).2 hdis
  · have eq := un hE (Finset.mem_insert_of_mem h)
    exact yn (eq ▸ Finset.mem_insert_self ..)
  · have eq := un hJ (Finset.mem_insert_of_mem h)
    exact yn (eq ▸ Finset.mem_insert_self ..)

theorem helpers (hq : InQ H) (bare : Bare H) (hg : Function.Injective g)
    (hb : Block.edges g t ⊆ p.lower) (hi : Inc p.lower (Block.inside g) = Block.edges g t)
    (ha : Disjoint (Block.inside g) (insert p.w (p.L ∪ p.S)))
    (support : verts (p.residual g) = p.remaining g)
    (hy : Inc p.G {p.y} = {insert p.y E, insert p.y J}) (hne : E ≠ J)
    (he : p.y ∉ E) (hj : p.y ∉ J) :
    (∃ a b, a ≠ b ∧ Helpful g t E J a ∧ Helpful g t E J b) ∧
    ∀ l, Helpful g t E J l → l ∈ p.remaining g ∧ p.w ≠ l ∧ p.v ≠ l := by
  have hE : insert p.y E ∈ p.G := (mem_inc.mp (show insert p.y E ∈ Inc p.G {p.y}
    by rw [hy]; simp)).1
  have hJ : insert p.y J ∈ p.G := (mem_inc.mp (show insert p.y J ∈ Inc p.G {p.y}
    by rw [hy]; simp)).1
  have sub := (verts_mono hb).trans p.lower_v
  have byn : p.y ∉ verts (Block.edges g t) := fun h => Finset.notMem_erase _ _ (sub h)
  have hit := p.touches bare hg hb hi ha hy
  refine ⟨two_contacts (hq.mono p.gsub) hg (hb.trans p.lower_sub) byn hE hJ hne he hj hit,?_⟩
  intro l hl
  have safe (x : ℕ) (hx : deg p.G x = 1) (hm : x ∈ p.remaining g) : x ≠ l := by
    rintro rfl
    exact p.outside_links hb hi hE hJ hx (support.symm ▸ hm) hl.1
  refine ⟨Finset.mem_sdiff.mpr ⟨?_,hl.2.1⟩,
    safe p.w p.lowW (p.retained hg hb ha (by simp)),
    safe p.v p.lowV (p.retained hg hb ha (by simp))⟩
  have hm := hl.1
  simp only [Finset.mem_union] at hm
  rcases hm with (h|h)|h
  · exact sub h
  · exact Finset.mem_erase.mpr ⟨fun h' => he (h' ▸ h),
      subset_verts hE (Finset.mem_insert_of_mem h)⟩
  · exact Finset.mem_erase.mpr ⟨fun h' => hj (h' ▸ h),
      subset_verts hJ (Finset.mem_insert_of_mem h)⟩

/-- Either reinsert the edge c,w,l or keep the old edge that contains
both helpful labels. This common statement handles the two alternatives
without presupposing which one must occur. -/
theorem replacement (hq : InQ H) (wv : p.w ∈ verts (p.residual g))
    (two : ∃ a b, a ≠ b ∧ Helpful g t E J a ∧ Helpful g t E J b)
    (loc : ∀ l, Helpful g t E J l → l ∈ p.remaining g ∧ p.w ≠ l ∧ p.v ≠ l) :
    ∃ R : Fam, InQ R ∧ p.residual g ⊆ R ∧ R.card ≤ (p.residual g).card + 1 ∧
      verts R ⊆ insert p.c (p.remaining g) ∧
      (∀ e ∈ R, p.c ∈ e → p.v ∉ e) ∧
      ∀ T : Pts, IsTransversal R T →
        p.c ∈ T ∨ p.w ∈ T ∨ ∃ l ∈ T, Helpful g t E J l := by
  obtain ⟨f,hf,wf⟩ := mem_verts.mp wv
  have sub : verts (p.residual g) ⊆ p.remaining g := del_ground p.lower_v
  have nc : p.c ∉ verts (p.residual g) := fun h => p.cg (p.rem_sub (sub h))
  have qr : InQ (p.residual g) := (p.lowerQ hq).mono (del_subset ..)
  have sub' := sub.trans (Finset.subset_insert p.c (p.remaining g))
  by_cases out : ∃ l, Helpful g t E J l ∧ l ∉ f
  · obtain ⟨l,hl,nlf⟩ := out
    obtain ⟨lm,wl,vl⟩ := loc l hl
    have cw : p.c ≠ p.w := fun h => p.cg (h.symm ▸ p.wg)
    have cl : p.c ≠ l := fun h => p.cg (h.symm ▸ p.rem_sub lm)
    have no : ∀ e ∈ p.residual g, p.w ∈ e → l ∉ e := by
      intro e he we le
      exact nlf (p.same_edge p.lowW (p.res_sub he) (p.res_sub hf) we wf ▸ le)
    refine ⟨insert {p.c,p.w,l} (p.residual g),leafQ qr nc cw cl wl no,
      Finset.subset_insert ..,Finset.card_insert_le ..,verts_ins ?_ sub',?_,?_⟩
    · have wm := sub wv
      simp [Finset.insert_subset_iff,wm,lm]
    · intro e he ce
      rcases Finset.mem_insert.mp he with rfl|h
      · have vc : p.v ≠ p.c := fun h => p.cg (h ▸ p.vg)
        simp [vc,p.vw,vl]
      exact (nc (subset_verts h ce)).elim
    intro T hT
    obtain ⟨x,hx⟩ := hT _ (Finset.mem_insert_self ..)
    obtain ⟨hx,xT⟩ := Finset.mem_inter.mp hx
    simp at hx
    rcases hx with rfl|rfl|rfl
    · exact Or.inl xT
    · exact Or.inr (Or.inl xT)
    exact Or.inr (Or.inr ⟨_,xT,hl⟩)
  obtain ⟨a,b,ab,ha,hb⟩ := two
  have af : a ∈ f := by_contra fun h => out ⟨a,ha,h⟩
  have bf : b ∈ f := by_contra fun h => out ⟨b,hb,h⟩
  have fa : ({p.w,a,b} : Pts) = f := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,wf,af,bf]
    rw [qr.l3.card3 f hf]
    simp [(loc a ha).2.1,(loc b hb).2.1,ab]
  refine ⟨p.residual g,qr,Finset.Subset.refl _,Nat.le_succ _,sub',
    fun _ h ce => (nc (subset_verts h ce)).elim,?_⟩
  intro T hT
  obtain ⟨x,hx⟩ := hT f hf
  obtain ⟨hx,xT⟩ := Finset.mem_inter.mp hx
  rw [← fa] at hx
  simp at hx
  rcases hx with rfl|rfl|rfl
  · exact Or.inr (Or.inl xT)
  · exact Or.inr (Or.inr ⟨_,xT,ha⟩)
  exact Or.inr (Or.inr ⟨_,xT,hb⟩)
end Descent.Window
