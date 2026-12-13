import TwoViews
/- Two points on one of the four demands suffice to allocate both sides of a join.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {H A B C D K R F L G : sys} {T W X Y e f g : link} {M : ℕ} {m : ℝ → ℕ}
  {v a b c d p q s i j x y z t u w l : ℝ}

def DoubleIn (A : sys) (e : link) := ∃ u ∈ e, ∃ v ∈ e, u ∈ verts A ∧ v ∈ verts A ∧ u ≠ v

def Leads (F D A B : sys) (e : link) := DoubleIn A e ∧ ∀ f ∈ D, f ≠ e → B ∈ meetingPieces F f

theorem four_start (size : D.card = 4) (he : e ∈ D) : ∃ f g h, Quad D e f g h := by
  have := Finset.card_erase_add_one he
  obtain ⟨f,g,h,fg,fh,gh,eq⟩ := Finset.card_eq_three.mp (show (D.erase e).card = 3 by omega)
  have aux {t} (ht : t ∈ ({f,g,h}:sys)) : e ≠ t := by
    rw [← eq] at ht
    exact (Finset.mem_erase.mp ht).1.symm
  exact ⟨f,g,h,by rw [← eq,Finset.insert_erase he],aux (by simp),aux (by simp),aux (by simp),fg,fh,gh⟩

namespace TwoView
variable (r : TwoView H K F D A B M x m)
include r
theorem first (he : e ∈ D) (miss : B ∉ meetingPieces F e) : Leads F D A B e := by
  obtain ⟨sub,card,rest⟩ := r.unseen he (fun h => miss (seen_iff.mp h).2)
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp card
  exact ⟨⟨u,by simp [eq],v,by simp [eq],sub (by simp [eq]),sub (by simp [eq]),ne⟩,rest⟩

theorem choose (j : (K \ F).card = 1) :
    (∃ e ∈ D, Leads F D A B e) ∨ (∃ e ∈ D, Leads F D B A e) := by
  by_cases b : FullContact F D B
  case neg =>
    unfold FullContact at b
    push Not at b
    obtain ⟨e,h,n⟩ := b
    exact .inl ⟨e,h,r.first h n⟩
  by_cases a : FullContact F D A
  case neg =>
    unfold FullContact at a
    push Not at a
    obtain ⟨e,h,n⟩ := a
    exact .inr ⟨e,h,r.swap.first h n⟩
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (K \ F).card by omega)
  have hd : e ∈ D := by rw [r.demands];exact Finset.mem_union_right _ he
  obtain ⟨p,pe,pa⟩ := met_point (a e hd)
  obtain ⟨q,qe,qb⟩ := met_point (b e hd)
  have pq : p ≠ q := fun eq => Finset.disjoint_left.mp r.s.dis (eq ▸ pa) qb
  obtain ⟨t,pt,qt,eq⟩ := exists_third r.ha.inA.1 (Finset.mem_sdiff.mp he).1 pe qe pq
  have te : t ∈ e := by rw [eq];simp
  rcases r.s.either (r.point hd te) with ta|tb
  · exact .inl ⟨e,hd,⟨p,pe,t,te,pa,ta,pt⟩,fun _ h _ => b _ h⟩
  exact .inr ⟨e,hd,⟨q,qe,t,te,qb,tb,qt⟩,fun _ h _ => a _ h⟩

theorem no_share (he : e ∈ D) (up : u ∈ e) (vq : v ∈ e) : ¬ (adjGraph A).Adj u v := by
  rintro adj
  obtain ⟨ne,f,hf,uf,vf⟩ := adj_iff_incident.mp adj
  rw [r.demands] at he
  rcases Finset.mem_union.mp he with h|h
  · exact linkDemands_nonadj r.base.a.inA r.strict.1 h up vq
      (adj_iff_incident.mpr ⟨ne,f,r.s.sub.trans r.sp.sub hf,uf,vf⟩)
  have eq := eq_of_two_common r.ha.inA.1 (Finset.mem_sdiff.mp h).1
    (r.sp.sub (r.s.sub hf)) ne up vq uf vf
  exact (Finset.mem_sdiff.mp h).2 (eq.symm ▸ r.s.sub hf)

theorem joint (j : (K \ F).card = 1) (he : e ∈ D) (hf : f ∈ D)
    (dbl : DoubleIn A e) (go : A ∈ meetingPieces F f) : CanMeet A {e,f} := by
  obtain ⟨u,ue,v,ve,ua,va,ne⟩ := dbl
  obtain ⟨z,zf,za⟩ := met_point go
  rw [Finset.pair_comm]
  by_contra bad
  have ip : Incomp A z u := by by_contra no;exact bad (pair_meet zf ue no)
  have iq : Incomp A z v := by by_contra no;exact bad (pair_meet zf ve no)
  have av := r.av _ za
  have := r.margin
  have := r.joined_cost j
  exact r.base.light.simple r.a r.c (by omega) (by omega) (by omega)
    (z:=z) (p:=u) (q:=v) ⟨za,ua,va,r.deg hf zf,r.deg he ue,r.deg he ve,av.ne_of_incomp ip,
      av.ne_of_incomp iq,ne,r.no_share he ue ve,ip,iq⟩

end TwoView
#print axioms TwoView.joint

end PA757.Review.Psi
