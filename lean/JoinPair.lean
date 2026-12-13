import JoinedSmall
/- Two demands on each side. An unseen demand must be an internal link.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

namespace TwoView
variable (r : TwoView H K F D A B M x b)
include r

theorem block (he : e ∈ D) (hf : f ∈ D) (ne : e ≠ f)
    (all : ∀ g ∈ D, g ≠ e → g ≠ f → B ∈ meetingPieces F g)
    (lim : D.card ≤ capacity b B + 2) : ¬ CanMeet A {e,f} := by
  intro ok
  have sub : ({e,f}:sys) ⊆ D :=
    Finset.insert_subset_iff.mpr ⟨he,Finset.singleton_subset_iff.mpr hf⟩
  have m : CanMeet B (D \ {e,f}) := by
    apply r.pcs.permits r.used B r.s.hb _ Finset.sdiff_subset
    · intro g hg
      obtain ⟨gd,hn⟩ := Finset.mem_sdiff.mp hg
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
      exact all g gd hn.1 hn.2
    have := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_pair ne] at this
    omega
  have h := r.s.meet ok m
  rw [Finset.union_comm,Finset.sdiff_union_of_subset sub] at h
  exact r.bad h

theorem joined_seen (j : (K \ F).card = 1) (cap : capacity b B = 2) :
    ∀ e ∈ D, B ∈ meetingPieces F e := by
  intro e he
  by_contra bad
  have miss : e ∉ seen F D B := fun hs => bad (seen_iff.mp hs).2
  obtain ⟨sub,h2,rest⟩ := r.unseen he miss
  have ex : ∃ f ∈ seen F D A, f ≠ e := by
    by_contra! no
    have := Finset.card_le_card (show seen F D A ⊆ {e} from
      fun _ hh => Finset.mem_singleton.mpr (no _ hh))
    rw [Finset.card_singleton] at this
    have := r.tend
    omega
  obtain ⟨f,hf,ne⟩ := ex
  obtain ⟨fd,seenA⟩ := seen_iff.mp hf
  obtain ⟨z,hz,za⟩ := met_point seenA
  have fail := r.block he fd ne.symm (fun g hg hn _ => rest g hg hn)
    (by rw [r.num,j,cap])
  obtain ⟨p,q,pq,rfl⟩ := Finset.card_eq_two.mp h2
  have pe : p ∈ ({p,q}:link) := by simp
  have qe : q ∈ ({p,q}:link) := by simp
  have ip : Incomp A z p := by
    by_contra no
    rw [Finset.pair_comm] at fail
    exact fail (pair_meet hz pe no)
  have iq : Incomp A z q := by
    by_contra no
    rw [Finset.pair_comm] at fail
    exact fail (pair_meet hz qe no)
  have av := r.av _ za
  have := r.margin
  have := r.joined_cost j
  apply r.base.light.simple r.a r.c (by omega) (by omega) (by omega) (z:=z) (p:=p) (q:=q)
  refine ⟨za,sub pe,sub qe,r.deg fd hz,r.deg he pe,r.deg he qe,av.ne_of_incomp ip,
    av.ne_of_incomp iq,pq,?_,ip,iq⟩
  intro adj
  obtain ⟨hn,g,hg,pg,qg⟩ := adj_iff_incident.mp adj
  exact r.free _ he (Finset.card_pair pq) _ pe _ qe
    (adj_iff_incident.mpr ⟨hn,g,r.s.sub hg,pg,qg⟩)

theorem joined_high (j : (K \ F).card = 1) (cap : capacity b B = 2) : False := by
  obtain ⟨W,sw,three⟩ := Finset.exists_subset_card_eq r.tend
  obtain ⟨e,f,g,ef,eg,fg,rfl⟩ := Finset.card_eq_three.mp three
  obtain ⟨he,ma⟩ := seen_iff.mp (sw (show e ∈ ({e,f,g}:sys) by simp))
  obtain ⟨hf,mb⟩ := seen_iff.mp (sw (show f ∈ ({e,f,g}:sys) by simp))
  obtain ⟨hg,mc⟩ := seen_iff.mp (sw (show g ∈ ({e,f,g}:sys) by simp))
  obtain ⟨p,pe,pa⟩ := met_point ma
  obtain ⟨q,qf,qa⟩ := met_point mb
  obtain ⟨z,zg,za⟩ := met_point mc
  have inc : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → ∀ u ∈ e, ∀ v ∈ f, Incomp A u v := by
    intro e he f hf ne u ue v vf
    by_contra no
    exact r.block he hf ne (fun i hi _ _ => r.joined_seen j cap _ hi)
      (by rw [r.num,j,cap]) (pair_meet ue vf no)
  have := r.margin
  have := r.joined_cost j
  exact r.joined_one j (r.base.light.incomp_three r.base.prior r.a r.c (by omega) (by omega)
    (by omega) pa qa za (r.deg he pe) (r.deg hf qf) (r.deg hg zg)
    (inc _ he _ hf ef _ pe _ qf) (inc _ he _ hg eg _ pe _ zg) (inc _ hf _ hg fg _ qf _ zg))

theorem no_join : (K \ F).card = 0 := by
  have := r.joins
  by_contra no
  have j : (K \ F).card = 1 := by omega
  have := cap_range b A
  have := cap_range b B
  have ap : capacity b A ≠ 2 := r.swap.joined_high j
  have bp : capacity b B ≠ 2 := r.joined_high j
  exact r.joined_rows j (cap_bad.mp (by omega)) (cap_bad.mp (by omega))

end TwoView
#print axioms TwoView.no_join
end PA757.Review.Psi
