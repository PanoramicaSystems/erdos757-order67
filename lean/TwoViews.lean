import Majority
/- Two pieces with a joining edge. Both pieces having a bad pair gives low rows.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure TwoView (H K F D A B : sys) (M : ℕ) (x : ℝ) (b : ℝ → ℕ) : Prop
    extends View H K F D M x b where
  s : Sides F A B

namespace TwoView
variable (r : TwoView H K F D A B M x b)
include r

theorem swap : TwoView H K F D B A M x b := ⟨r.toView,r.s.rev⟩
theorem a : Allowed A := r.pcs.a.component r.s.ha
theorem c : CutFree A := r.pcs.free _ r.s.ha
theorem av : AllAvail A := r.pcs.av _ r.s.ha
theorem subA : A ⊆ H := (r.strict_piece r.s.ha).1
theorem margin : A.card + 4 ≤ M := by
  have := r.s.smaller
  have := r.small
  omega
theorem tend : 3 ≤ (seen F D A).card := r.see3 r.s
theorem deg (he : e ∈ D) (hy : y ∈ e) : E757.deg A y ≤ 2 :=
  (deg_mono r.s.sub _).trans (r.lm he hy)
theorem order : (verts A).card + (verts B).card + 1 = (verts H).card := by rw [← r.s.n,r.n]
theorem edges : A.card + B.card + (K \ F).card + 3 = H.card := by
  have := Finset.card_sdiff_add_card_eq_card r.sp.sub
  have := r.s.m
  have := r.m
  omega
theorem cover : tau A + tau B + 1 = tau H := by rw [← r.s.t,← r.t]
theorem bill : val A + val B ≤ val H + 180 - 135*((K \ F).card : ℤ) := by
  have c := r.s.price b
  rw [cost_eq A,cost_eq B] at c
  have := r.s.w b
  have := r.cost_le
  have := r.weight_eq
  omega
theorem pair_kind (bad : BadPair A b) : HasPair A := by
  obtain ⟨p,hp,q,hq,bp,bq,ip⟩ := bad
  have l := r.low.piece r.s.ha
  exact ⟨p,hp,q,hq,l _ hp (by rwa [restrictMarks_apply hp]),l _ hq
    (by rwa [restrictMarks_apply hq]),ip⟩

theorem lone (e : A.card = 1) : Vector A 3 1 1 ∧ 52 = val A := by
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp e
  have h3 := r.a.inA.1.card3 _ (show g ∈ A by rw [hg];simp)
  rw [hg]
  exact ⟨⟨by rw [verts_singleton,h3],Finset.card_singleton _,tau_singleton h3⟩,(value_single h3).symm⟩

theorem bad_row (bad : BadPair A b) (v : val A ≤ 37) :
    Row A 10 7 4 1 ∨ Row A 22 17 9 1 := by
  have := r.margin
  exact (r.base.prior.table r.base.i r.a r.c (by omega) (by omega) (.inr (r.pair_kind bad))).two
    (by omega)

theorem unseen (he : e ∈ D) (miss : e ∉ seen F D B) : e ⊆ verts A ∧ e.card = 2 ∧
    ∀ g ∈ D, g ≠ e → B ∈ meetingPieces F g := by
  have sub : e ⊆ verts A := by
    intro y hy
    exact (r.s.either (r.point he hy)).resolve_right
      (fun yb => miss (seen_iff.mpr ⟨he,meeting_of_mem r.s.hb hy yb⟩))
  have es : e ∈ linkDemands H K := ((Finset.mem_union.mp (r.demands ▸ he :
    e ∈ linkDemands H K ∪ (K \ F)))).resolve_right (fun hj => r.sp.crosses _ hj _ r.s.ha sub)
  have eq : seen F D B = D.erase e := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      exact Finset.mem_erase.mpr ⟨fun h => miss (h ▸ hg),seen_sub hg⟩
    have := Finset.card_erase_add_one he
    have := r.swap.tend
    have := r.num
    have := r.joins
    omega
  exact ⟨sub,r.pair es,fun g hg ne =>
    (seen_iff.mp (show g ∈ seen F D B by rw [eq];exact Finset.mem_erase.mpr ⟨ne,hg⟩)).2⟩

theorem joined_cost (j : (K \ F).card = 1) : val A ≤ 62 := by
  have := r.bill
  have := r.base.v
  have := r.pcs.pos _ r.s.hb
  omega

end TwoView
#print axioms TwoView.unseen
end PA757.Review.Psi
