import Grounds
import Lifts
import Closing

/-! First compression, then removal of the seven-point interior.
The ground of the compressed family is defined before its support is known. -/
namespace Descent
open Liu757 OpenProblemsLab.HY

abbrev Bound : Prop := ∀ {E : Fam}, InQ E → 9 * τ E ≤ 3 * (verts E).card + E.card

namespace Window
variable {H : Fam} (p : Window H)

theorem lowerQ (hq : InQ H) : InQ p.lower := (hq.mono p.gsub).mono p.lower_sub

theorem auxQ (hq : InQ H) : InQ p.aux := by
  refine p.frame.valid p.w p.wl p.wn p.lower (p.lowerQ hq)
    (p.lg.mono_right (verts_mono p.lower_sub)) ?_
  intro e he hw
  refine Finset.disjoint_left.mpr ?_
  intro x hx xs
  have low := p.leaves x (by simp [xs])
  exact leaves_separate (hq.mono p.gsub) p.gap p.largeG p.lowW low
    (fun eq => p.wn (eq.symm ▸ xs)) e (p.lower_sub he) hw hx

theorem aux_leaf : deg p.aux p.v = 1 := by
  have ha : p.v ∉ verts (p.A p.w) := by
    have vl := Finset.disjoint_left.mp p.lg.symm p.vg
    rw [p.frame.vertsA _ p.wl p.wn]
    simp [p.vw,vl,p.vn]
  have hem : (p.A p.w).filter (p.v ∈ ·) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    exact ha (mem_verts.mpr ⟨e,Finset.mem_filter.mp he⟩)
  unfold aux deg
  rw [Finset.filter_union,hem,Finset.empty_union]
  exact p.live

theorem lower_low : ∀ x ∈ insert p.w p.S, deg p.lower x ≤ 1 := by
  intro x hx
  exact (lower_deg p.lower_sub x).trans (p.leaves x (Finset.mem_insert_of_mem hx)).le

/-- The equality forced by the first lift. The degree in G is one less
than the degree in the original host. -/
theorem compression (bound : Bound) (prop4 : PropFour ℕ) (hq : InQ H)
    (gap : (verts H).card = H.card + 2) (tight : 3 * (verts H).card + H.card = 9 * τ H) :
    deg p.G p.y = 2 ∧ ∃ (t : Fin 3) (g : Fin 9 → ℕ),
      Function.Injective g ∧ Block.edges g t ⊆ p.lower ∧
      Inc p.lower (Block.inside g) = Block.edges g t ∧
      Disjoint (Block.inside g) (insert p.w (p.L ∪ p.S)) := by
  have aq := p.auxQ hq
  have fg := p.lg.mono_right (verts_mono p.lower_sub)
  have sc : insert p.w p.S ⊆ p.ground :=
    (Finset.subset_insert ..).trans p.smallSide
  have sub : verts p.aux ⊆ p.L ∪ p.ground :=
    p.frame.on_ground p.wl p.wn p.lower_v (sc (by simp)) ((Finset.subset_insert ..).trans sc)
  have card : p.aux.card = p.L.card + p.lower.card :=
    p.frame.add_count p.wl p.wn fg
  have vcard := Finset.card_union_of_disjoint (p.lg.mono_right p.ground_sub)
  have sv := Finset.card_le_card sub
  have cost := p.aux_cost hq aq
  have lc := p.lowcount
  have hc := p.hcount
  have gc := p.ground_size
  have hh := p.high
  have leaf := p.aux_leaf
  have pos : 9 * τ p.aux < 3 * (verts p.aux).card + p.aux.card := by
    by_contra! h
    exact tight_no_leaf bound prop4 aq h p.v leaf
  have hd : deg p.G p.y = 2 := by omega
  obtain ⟨t,g,hg,hb,hi⟩ := slack_leaf_intact bound prop4 aq sub (by omega)
    ⟨p.v,leaf⟩ (by omega)
  obtain ⟨hb',ha⟩ := p.frame.avoid _ p.wl p.wn p.lower fg p.lower_low t g hg hb hi
  refine ⟨hd,t,g,hg,hb',?_,ha⟩
  apply Finset.Subset.antisymm _ (Block.removable hg hb').contact
  intro e he
  rw [← hi]
  obtain ⟨h1,h2⟩ := mem_inc.mp he
  exact mem_inc.mpr ⟨Finset.mem_union_right _ h1,h2⟩

def residual (g : Fin 9 → ℕ) : Fam := del p.lower (Block.inside g)
def remaining (g : Fin 9 → ℕ) : Pts := p.ground \ Block.inside g

variable {g : Fin 9 → ℕ} {t : Fin 3}

theorem retained (hg : Function.Injective g) (hb : Block.edges g t ⊆ p.lower)
    (ha : Disjoint (Block.inside g) (insert p.w (p.L ∪ p.S))) :
    insert p.v (insert p.w p.S) ⊆ p.remaining g := by
  intro i hi
  refine Finset.mem_sdiff.mpr ⟨p.smallSide hi,?_⟩
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact LeafProof.outside hg hb p.live
  exact Finset.disjoint_left.mp ha.symm (by
    rcases Finset.mem_insert.mp hi with rfl|hi <;> simp [*])

theorem survives (hq : InQ H) (hd : deg p.G p.y = 2) (hg : Function.Injective g)
    (hb : Block.edges g t ⊆ p.lower)
    (hi : Inc p.lower (Block.inside g) = Block.edges g t)
    (ha : Disjoint (Block.inside g) (insert p.w (p.L ∪ p.S))) :
    verts (p.residual g) = p.remaining g ∧
    (p.residual g).card + 8 = p.G.card ∧
    (p.remaining g).card = (p.residual g).card + 2 := by
  have rm := Block.removable hg hb
  have ip := inc_card_add_del p.lower (Block.inside g)
  rw [hi,rm.six] at ip
  have lc := p.lowcount
  have gc := p.ground_size
  have vs := Finset.card_sdiff_add_card_eq_card (rm.used.trans p.lower_v)
  rw [rm.seven] at vs
  have gp : (p.remaining g).card = (p.residual g).card + 2 := by
    unfold remaining residual
    omega
  have live := Finset.card_le_card (p.retained hg hb ha)
  rw [Finset.card_insert_of_notMem (by simp [p.vw,p.vn]),
      Finset.card_insert_of_notMem p.wn] at live
  have := p.frame.size
  exact ⟨peel_support ((p.lowerQ hq).mono (del_subset ..)) (del_ground p.lower_v) gp
    (by omega),by unfold residual; omega,gp⟩

end Window
end Descent
