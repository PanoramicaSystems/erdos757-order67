import WingExit
/- End of ordinary cycles. Both bounded inductions are now reduced to LocalInput.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
open PA757.Cycles (neighbor_loss nonneighbor_loss inc unequal_deg)
namespace PA757.Review.Psi.Rings
variable {H : sys} {x y z w u v a b c d p q r t : ℝ} {e f g T : link}
namespace Gap
variable (j : Gap H x y z)
include j

theorem impossible : False := by
  have a := j.allowed.mono j.last_sub
  have m := j.last_margin
  have he := j.s.root.prior
  have c := j.last_cost.1
  obtain ⟨F,sp⟩ := he.splits a j.last_suff (by omega) (by omega)
  have p := split_pieces he j.s.root.light a sp (by omega) (fun _ => by omega) (by omega) (by omega)
  have cap := cost_split a.inA sp
  obtain ⟨w,hw⟩ := j.last_n
  rw [← sp.verts_eq] at hw
  let C := compOf F w
  have hc : C ∈ comps F := mem_comps.mpr ⟨w,hw,rfl⟩
  have cs := (isClosedIn_of_mem_comps hc).1.trans sp.sub
  have bd := ((j.last_boundary.down sp.sub).piece hc).bound
  have := j.contact cs
  have lo := cost_comp_ge p.s hc
  have hi := p.budget hc
  have := p.pos C hc
  have hcost := cost_eq C (remark j.last F j.remMarks)
  have ss : C ⊂ H := Finset.ssubset_iff_subset_ne.mpr
    ⟨cs.trans (j.last_sub.trans (rmSub H x y z)),by
      have := Finset.card_le_card (cs.trans j.last_sub)
      have := j.m_small
      intro h;have : C.card = H.card := congrArg _ h; omega⟩
  have := j.s.root.border52 ss (nonempty_of_mem_comps hc) (by omega)
  omega

end Gap

theorem Frame.impossible (s : Frame H) : False := by
  apply s.no_square
  intro x y z h k hne
  by_contra hn
  obtain ⟨L⟩ := s.wing h
  obtain ⟨R⟩ := s.wing k.rev
  exact Gap.impossible ⟨s,L,R,hne,hn⟩

end PA757.Review.Psi.Rings

namespace PA757.Review
open Psi

theorem no_challenge : NoChallenge := fun _ M h => Rings.Frame.impossible ⟨M,h⟩

theorem subcubic_of_local (i : LocalInput) : SubcubicInput :=
  NoChallenge.subcubic no_challenge i

theorem exact67_of_finite (i : LocalInput) (h21 : No21Input) (sm : SmallInput) :
    Chain.Exact 67 38 := exact67_of_inputs (subcubic_of_local i) h21 sm

#print Psi.LocalInput
#check @exact67_of_finite
#print axioms subcubic_of_local
#print axioms exact67_of_finite
end PA757.Review
