import JoinHeavy
/- At a join on nonsingletons a forced incompatibility triangle leads to a contradiction.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q s i j x y z t u w l : ℝ}

variable {o : link}

namespace TwoView
variable (r : TwoView H K F D A B M x m)
include r

theorem deny (p : Quad D e f g o) (a : CanMeet A {e,f}) (b : CanMeet B {g,o}) : False :=
  r.bad (demand_mono (r.s.meet a b) p.cov)

theorem forced (j : (K \ F).card = 1) (p : Quad D e f g o) (lead : Leads F D A B e)
    {y z} (yg : y ∈ g) (zo : z ∈ o) : Incomp B y z := by
  obtain ⟨he,hf,hg,ho⟩ := p.mem
  by_cases fa : A ∈ meetingPieces F f
  · by_contra no
    exact r.deny p (r.joint j he hf lead.1 fa) (pair_meet yg zo no)
  have l := r.swap.first hf fa
  exact (r.deny p.swap23 (r.joint j he hg lead.1 (l.2 _ hg p.fg.symm))
    (r.swap.joint j hf ho l.1 (lead.2 _ ho p.eh.symm))).elim

theorem one_forced (j : (K \ F).card = 1) (he : e ∈ D) (lead : Leads F D A B e) :
    B.card = 1 := by
  obtain ⟨f,g,h,p⟩ := four_start (by rw [r.num,j]) he
  obtain ⟨_,hf,hg,hh⟩ := p.mem
  obtain ⟨u,uf,ub⟩ := met_point (lead.2 _ hf p.ef.symm)
  obtain ⟨v,vg,vb⟩ := met_point (lead.2 _ hg p.eg.symm)
  obtain ⟨w,wh,wb⟩ := met_point (lead.2 _ hh p.eh.symm)
  have := r.swap.margin
  have := r.swap.joined_cost j
  exact r.base.light.incomp_three r.base.prior r.swap.a r.swap.c (by omega) (by omega)
    (by omega) ub vb wb (r.swap.deg hf uf) (r.swap.deg hg vg) (r.swap.deg hh wh)
    (r.forced j p.swap34.swap23 lead uf vg) (r.forced j p.swap23 lead uf wh)
    (r.forced j p lead vg wh)

theorem joined_rows (j : (K \ F).card = 1) (p : BadPair A m) (q : BadPair B m) : False := by
  have bill := r.bill
  have := r.base.v
  have := r.pcs.pay _ r.s.ha p
  have := r.pcs.pay _ r.s.hb q
  rcases r.choose j with ⟨e,he,l⟩|⟨e,he,l⟩
  · have := r.one_forced j he l
    rcases r.swap.bad_row q (by omega) with w|w <;> have := w.1.edges <;> omega
  have := r.swap.one_forced j he l
  rcases r.bad_row p (by omega) with w|w <;> have := w.1.edges <;> omega

#print axioms joined_rows
end TwoView

end PA757.Review.Psi
