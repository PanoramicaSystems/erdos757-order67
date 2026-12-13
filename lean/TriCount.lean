import TriCross
/- Paying for a leaf and counting requests after a split.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem pair_joins_size (a : InA H) (hd : ∀ e ∈ D, 2 ≤ e.card) (sub : W ⊆ D ∪ (H \ F)) :
    2 * W.card + (W ∩ (H \ F)).card ≤ size W ∧
    3 * W.card ≤ size W + D.card := by
  let L := H \ F
  have hs : W \ L ⊆ D := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (sub he)).resolve_right hn
  have h := pair_size_lower (fun _ he => hd _ (hs he))
  have h3 : (∑ e ∈ W ∩ L, e.card) = 3 * (W ∩ L).card := by
    rw [Finset.sum_congr rfl (g:=fun _ => (3:ℕ)) (fun e he =>
      a.1.card3 e (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).1)]
    simp [Nat.mul_comm,L]
  have := Finset.card_sdiff_add_card_inter W L
  have := Finset.card_le_card hs
  have su : (∑ e ∈ W \ L, e.card) + (∑ e ∈ W ∩ L, e.card) = size W := by
    have hj : Disjoint (W \ L) (W ∩ L) := Finset.disjoint_left.mpr fun _ h g =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp g).2
    rw [← Finset.sum_union hj, Finset.sdiff_union_inter]
    rfl
  change 2 * W.card + (W ∩ L).card ≤ size W ∧ _
  omega

theorem Pieces.pair_budget (p : Pieces F b) (ha : A ∈ comps F) (hc : C ∈ comps F)
    (n : A ≠ C) : cost A b + cost C b ≤ cost F b := by
  have := p.subset (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hc⟩)
  rwa [Finset.sum_pair n] at this

theorem Pieces.with_leaf (p : Pieces F b) (l : Light M N) (m : F.card ≤ M) (n : F.card < N)
    (du : deg F u = 1) (hc : C ∈ comps F) :
    25 + 45*((weight C b : ℤ)-2) ≤ cost F b ∧
      (deg C u = 1 ∨ cost C b + 25 ≤ cost F b) := by
  have hv : u ∈ verts F := mem_verts_of_deg_pos (by omega)
  let A := compOf F u
  have ha : A ∈ comps F := mem_comps.mpr ⟨u,hv,rfl⟩
  have da : deg A u = 1 := (component_deg ha (mem_verts_compOf hv)).trans du
  have va : 25 ≤ val A := by
    by_contra! h
    have := Finset.card_le_card (isClosedIn_of_mem_comps ha).1
    exact (l A (p.a.component ha) (p.free _ ha) (by omega) (by omega) (by omega)).1 u da
  have := cost_eq C b
  by_cases eq : A = C
  · rw [eq] at da va
    have := p.budget hc
    exact ⟨by omega,.inl da⟩
  have := cost_comp_ge p.s ha
  have := p.pos _ hc
  have := p.pair_budget ha hc eq
  exact ⟨by omega,.inr (by omega)⟩

theorem retained_leaf (sp : Splits T b F) (du : deg T u = 1) : deg F u = 1 := by
  have hv : u ∈ verts F := by rw [sp.verts_eq]; exact mem_verts_of_deg_pos (by omega)
  have := one_le_deg hv
  have := deg_mono sp.sub u
  omega

structure TriFail (T F D W : sys) (b : ℝ → ℕ) (u : ℝ) : Prop where
  tr : Trio T D b
  c : Connected T
  sp : Splits T b F
  hj : (T \ F).Nonempty
  sub : W ⊆ D ∪ (T \ F)
  r : Failure F (remark T F b) W
  max : cost F (remark T F b) ≤ 225
  du : deg F u = 1

theorem Post.cut_case (s : Post K T D b u) (l : Light M N) (he : Prior M)
    (hm : K.card ≤ M) (hn : K.card ≤ N) (v : val K ≤ 52)
    (c : Connected T) (cut : ¬ CutFree T) : ∃ F W, TriFail T F D W b u := by
  have := s.price
  have := s.small
  have av := l.avail_leaf he s.a s.s (by omega) (by omega) (by omega) s.leaf (mark_of s.used s.hv)
  obtain ⟨F,sp⟩ := he.all_splits s.a s.s (by omega) (by omega) av
  have pcs := split_pieces he l s.a sp (by omega) (fun _ => by omega) (by omega) (by omega)
  obtain ⟨W,sub,r⟩ := split_failure s.a sp pcs s.lm s.used
    (.of_pairs (fun _ h => (s.pair _ h).ge)) s.free (fun _ h => (s.pair _ h).le) s.bad
  exact ⟨F,W,s.toTrio,c,sp,sp.joins_nonempty s.a.inA c cut,sub,r,
    (cost_split s.a.inA sp).trans (by omega),retained_leaf sp s.leaf⟩

namespace TriFail
variable (h : TriFail T F D W b u)
include h

theorem count (l : Light M N) (m : T.card ≤ M) (n : T.card < N) :
    W.card = 2 ∨
    (W.card = 4 ∧ (touched F W).card = 3 ∧ marks F W (remark T F b) = 9 ∧ size W = 9) := by
  have h4 := h.tr.count
  have ⟨sz,sz'⟩ := pair_joins_size h.tr.a.inA (fun _ he => (h.tr.pair _ he).ge) h.sub
  have a := h.r.lt
  have b0 := h.r.paid
  have c := h.r.two
  have d := h.r.one
  have e := h.r.price
  have f := (h.r.pcs.short_cost h.r.short).1
  have g := h.max
  by_cases two : W.card = 2
  · exact .inl two
  by_cases big : 4 ≤ W.card
  · exact .inr (by omega)
  exfalso
  by_cases eq : marks F W (remark T F b) ≤ size W
  · have := covers_all h.tr.a.inA h.sp h.c h.hj h.tr.used h.sub (Finset.card_pos.mp d) eq
    have := h.tr.w
    have := h.hj.card_pos
    omega
  have no := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (show (W ∩ (T \ F)).card = 0 by omega))
  have := extra_joins h.sp h.c h.hj h.tr.used h.sub no
  obtain ⟨C,ht⟩ := Finset.card_eq_one.mp (show (touched F W).card = 1 by omega)
  have hc := touch_sub (show C ∈ touched F W by rw [ht];simp)
  have := Finset.card_le_card h.sp.sub
  have := (h.r.pcs.with_leaf l (by omega) (by omega) h.du hc).1
  have hw : marks F W (remark T F b) = weight C (remark T F b) := by simp [marks,ht]
  omega

end TriFail
#print axioms TriFail.count
end PA757.Review.Psi
