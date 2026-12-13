import Counting
/- The conditional kernel theorem. The three hypotheses are named and
   printed below, with their paper/finite proofs supplied separately.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths
namespace PA757.Review
variable {H P : sys} {I A : Finset ℝ} {S U : Finset sys}

theorem Stage.restored (d : Stage H I P) (v : Division H I P S U) (sub : A ⊆ I)
    (h2 : ∀ x ∈ A, (satellites H I P x).card = 2 ∧ satellites H I P x ⊆ S)
    (dis : (↑A : Set ℝ).PairwiseDisjoint (satellites H I P)) :
    Restored P A (extension H I P) := by
  intro J hj
  have ji := hj.trans sub
  obtain ⟨b,n,_,t⟩ := d.zone_numbers ji
  refine ⟨d.zone_adm ji,d.zone_conn ji,b,?_⟩
  let W := J.biUnion (satellites H I P)
  have ws : W ⊆ S := Finset.biUnion_subset_iff_forall_subset.mpr fun x hx => (h2 x (hj hx)).2
  have hd : (↑J : Set ℝ).PairwiseDisjoint (satellites H I P) :=
    fun _ hx _ hy hne => dis (hj hx) (hj hy) hne
  have hw : W.card = J.card*2 := by
    unfold W
    rw [Finset.card_biUnion hd,Finset.sum_congr rfl (show ∀ x ∈ J, (satellites H I P x).card = 2
      from fun x hx => (h2 x (hj hx)).1),Finset.sum_const,smul_eq_mul]
  have hp : P ∉ W := by
    intro h
    obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp h
    exact (sat_iff.mp h).1 rfl
  have hn : ∀ C ∈ W, (verts C).card = 3 := fun C h => (v.one C (ws h)).1
  have ht : ∀ C ∈ W, tau C = 1 := fun C h => (v.one C (ws h)).2.2
  have ep : pieces H I P J = insert P W := rfl
  rw [ep,Finset.sum_insert hp,Finset.sum_congr rfl hn,Finset.sum_const,smul_eq_mul] at n
  rw [ep,Finset.sum_insert hp,Finset.sum_congr rfl ht,Finset.sum_const,smul_eq_mul] at t
  change (verts (zone H I P J)).card = _ ∧ tau (zone H I P J) = _
  omega

theorem Stage.impossible (d : Stage H I P) (tr : TightThrough 67) (sm : SmallInput)
    (np : (verts P).card ≠ 8) : False := by
  obtain ⟨S,U,v⟩ := d.divide sm tr np
  obtain ⟨hn,hm⟩ := d.totals v
  obtain ⟨A,sub,cnt,h2,dis⟩ := d.allocate v
  have hr := d.restored v sub h2 dis
  have hi := Finset.card_le_card (verts_mono ((d.zone_sub sub).trans (del_subset H _)))
  change (verts (grow P A (extension H I P))).card ≤ _ at hi
  rw [d.n,(hr A (Finset.Subset.refl _)).2.2.2.1] at hi
  exact finish_charges (large_contact (leaf_input tr) (size_input tr))
    d.padm d.pconn d.bp d.hw S.card U.card I.card hn hm cnt hi
    (fun x hx => d.bridge tr np (sub hx) (h2 x hx).1) hr

theorem no_critical_of_inputs (hp : SubcubicInput) (h21 : No21Input) (sm : SmallInput) :
    ¬ ∃ F, Critical67 F := by
  rintro ⟨F,h⟩
  have tr := tight_through hp h21 sm 67 le_rfl
  obtain ⟨I,P,d,np⟩ := ready_stage hp sm tr h
  exact d.impossible tr sm np

theorem exact67_of_inputs (hp : SubcubicInput) (h21 : No21Input) (sm : SmallInput) :
    Chain.Exact 67 38 :=
  PA757.exact67_iff.mpr (no_critical_of_inputs hp h21 sm)

#print SubcubicInput
#print Num.chamber
#print Num.leafBound
#print Num.lowOrder
#print No21Input
#print SmallInput
#print PQR
#print P32
#check @exact67_of_inputs
#print axioms exact67_of_inputs
end PA757.Review
