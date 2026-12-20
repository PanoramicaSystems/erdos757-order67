import Window
import Contacts

/-!
# Lifting transversals at the two window replacements
-/

namespace Descent.Window

open Liu757 OpenProblemsLab.HY

/-- The compressed family keeps the frame at w and deletes y from G. -/
def aux {H : Fam} (p : Window H) : Fam := p.A p.w ∪ del p.G {p.y}

private theorem enlarge {e T U : Pts} (h : (e ∩ T).Nonempty) (hs : T ⊆ U) :
    (e ∩ U).Nonempty := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨he,ht⟩ := Finset.mem_inter.mp ha
  exact ⟨a,Finset.mem_inter.mpr ⟨he, hs ht⟩⟩

/-- Restore y and one path vertex. If the old frame is covered already,
choose c. Otherwise the chosen w permits us to spend that point on b. -/
theorem aux_cost {H : Fam} (p : Window H) (hq : InQ H) (ha : InQ p.aux) :
    τ H ≤ τ p.aux + 2 := by
  obtain ⟨T,hT,ht⟩ := ha.clean.opt
  have hw : IsTransversal (p.A p.w) T := hT.mono Finset.subset_union_left
  have hg : IsTransversal (del p.G {p.y}) T := hT.mono Finset.subset_union_right
  have hstep : ∃ q : ℕ, IsTransversal (p.A p.b) (insert q T) ∧
      (q = p.c ∨ (q = p.b ∧ p.w ∈ T)) := by
    rcases p.frame.lift p.b p.w T hw with h|⟨hw',h⟩
    · exact ⟨p.c,fun e he => enlarge (h e he) (Finset.subset_insert ..),Or.inl rfl⟩
    · exact ⟨p.b,h,Or.inr ⟨rfl,hw'⟩⟩
  obtain ⟨q,ha',hq'⟩ := hstep
  have hdel : IsTransversal (del H {p.y}) (insert q T) := by
    intro e he
    obtain ⟨he,hd⟩ := mem_del.mp he
    rw [p.shape] at he
    rcases Finset.mem_union.mp he with he|he
    · exact ha' e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact ⟨q,Finset.mem_inter.mpr
        ⟨by rcases hq' with rfl|⟨rfl,_⟩ <;> simp, Finset.mem_insert_self ..⟩⟩
    rcases Finset.mem_insert.mp he with rfl|he
    · rcases hq' with rfl|⟨_,hw'⟩
      · exact ⟨p.c,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_self ..⟩⟩
      · exact ⟨p.w,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_of_mem hw'⟩⟩
    rcases Finset.mem_insert.mp he with rfl|he
    · exact (Finset.disjoint_left.mp hd (show p.y ∈ ({p.d,p.y,p.z} : Pts) by simp)
        (Finset.mem_singleton_self _)).elim
    exact enlarge (hg e (mem_del.mpr ⟨he,hd⟩)) (Finset.subset_insert ..)
  have hbound := tau_del_le hq.clean {p.y}
  rw [Finset.card_singleton] at hbound
  have hcard := (tau_le hdel).trans (Finset.card_insert_le q T)
  omega

/-- The local choices for restoring the last two path vertices. Only one of
them needs to be paid for, in addition to the three points for the block. -/
private theorem choose {H : Fam} (p : Window H) {g : Fin 9 → ℕ} {t : Fin 3}
    {E J : Pts} (hg : Function.Injective g) (hb : Block.edges g t ⊆ p.G) {T : Pts}
    (pay : p.c ∈ T ∨ p.w ∈ T ∨ ∃ l ∈ T, Helpful g t E J l) :
    ∃ q : ℕ, ∃ S : Pts, S.card ≤ 3 ∧ (q = p.d ∨ q = p.y) ∧
      (p.c ∈ T ∨ p.w ∈ T ∨ q = p.d) ∧
      IsTransversal (Block.edges g t) (T ∪ S) ∧
      (insert p.y E ∩ insert q (T ∪ S)).Nonempty ∧
      (insert p.y J ∩ insert q (T ∪ S)).Nonempty := by
  by_cases hp : p.c ∈ T ∨ p.w ∈ T
  · have hr := Block.removable hg hb
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (Block.inside g).card by rw [hr.seven]; decide)
    obtain ⟨S,_,hs,hS⟩ := hr.prescribe a ha
    exact ⟨p.y,S,hs,Or.inr rfl,hp.imp_right Or.inl,
      fun e he => enlarge (hS e he) Finset.subset_union_right,
      ⟨p.y,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩⟩,
      ⟨p.y,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,Finset.mem_insert_self ..⟩⟩⟩
  obtain ⟨l,hl,_,_,S,hs,hS,hE,hJ⟩ :=
    (or_assoc.mpr pay).resolve_left hp
  have sub : insert l S ⊆ T ∪ S :=
    Finset.insert_subset (Finset.mem_union_left _ hl) Finset.subset_union_right
  have both (e : Pts) (he : (e ∩ insert l S).Nonempty) :
      (insert p.y e ∩ insert p.d (T ∪ S)).Nonempty := by
    obtain ⟨a,ha⟩ := he
    obtain ⟨hae,haS⟩ := Finset.mem_inter.mp ha
    exact ⟨a,Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem hae, Finset.mem_insert_of_mem (sub haS)⟩⟩
  exact ⟨p.d,S,hs,Or.inl rfl,Or.inr (Or.inr rfl),
    fun e he => enlarge (hS e he) sub, both _ hE, both _ hJ⟩

/-- Lift a transversal of the stripped family using either c or w already
chosen, or a helpful point which pays both links with the block completion. -/
theorem final_cost {H : Fam} (p : Window H) {g : Fin 9 → ℕ} {t : Fin 3}
    {E J : Pts} (hg : Function.Injective g) (hb : Block.edges g t ⊆ p.G)
    (hy : Inc p.G {p.y} = {insert p.y E, insert p.y J})
    (hi : Inc (del p.G {p.y}) (Block.inside g) = Block.edges g t)
    {T : Pts}
    (cov : IsTransversal
      (p.A p.b ∪ insert {p.b,p.c,p.v} (del (del p.G {p.y}) (Block.inside g))) T)
    (pay : p.c ∈ T ∨ p.w ∈ T ∨ ∃ l ∈ T, Helpful g t E J l) :
    τ H ≤ T.card + 4 := by
  obtain ⟨q,S,hs,hdy,hcw,hS,hE,hJ⟩ := choose p hg hb pay
  have sub : T ⊆ insert q (T ∪ S) :=
    Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hall : IsTransversal H (insert q (T ∪ S)) := by
    intro e he
    rw [p.shape] at he
    rcases Finset.mem_union.mp he with he|he
    · exact enlarge (cov e (Finset.mem_union_left _ he)) sub
    rcases Finset.mem_insert.mp he with rfl|he
    · exact enlarge (cov _ (Finset.mem_union_right _ (Finset.mem_insert_self ..))) sub
    rcases Finset.mem_insert.mp he with rfl|he
    · rcases hcw with hc|hw|rfl
      · exact ⟨p.c,Finset.mem_inter.mpr ⟨by simp,sub hc⟩⟩
      · exact ⟨p.w,Finset.mem_inter.mpr ⟨by simp,sub hw⟩⟩
      · exact ⟨p.d,Finset.mem_inter.mpr ⟨by simp,Finset.mem_insert_self ..⟩⟩
    rcases Finset.mem_insert.mp he with rfl|he
    · exact ⟨q,Finset.mem_inter.mpr
        ⟨by rcases hdy with rfl|rfl <;> simp,Finset.mem_insert_self ..⟩⟩
    by_cases hd : Disjoint e {p.y}
    · have hdel : e ∈ del p.G {p.y} := mem_del.mpr ⟨he,hd⟩
      by_cases hd' : Disjoint e (Block.inside g)
      · exact enlarge (cov e (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (mem_del.mpr ⟨hdel,hd'⟩)))) sub
      have hbase : e ∈ Block.edges g t := hi ▸ mem_inc.mpr ⟨hdel,hd'⟩
      exact enlarge (hS e hbase) (Finset.subset_insert ..)
    have hlink : e ∈ Inc p.G {p.y} := mem_inc.mpr ⟨he,hd⟩
    rw [hy,Finset.mem_insert,Finset.mem_singleton] at hlink
    rcases hlink with rfl|rfl
    · exact hE
    · exact hJ
  have hcard := (tau_le hall).trans (Finset.card_insert_le q (T ∪ S))
  have hunion := Finset.card_union_le T S
  omega

end Descent.Window
