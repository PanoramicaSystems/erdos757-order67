import Choice67
import GridDirect20
import GridSwap20
import GridPush20
import GridArc20
/- No extra finite or arithmetic inputs remain. The result uses the supplied exact67_iff.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths PA757.Review.Psi
namespace PA757.Review
namespace Tables

theorem deny_list {gs : List Grid} {ws : List Step}
    (tested : cubicTest 20 15 8 rem20Rows gs ws) : AllDenied gs := by
  intro K r h
  have s : Instance K 20 15 8 :=
    ⟨r.a.inA,r.c,r.v.verts.ge,r.v.edges.symm,r.v.cover.ge,by rw [r.v.edges];decide⟩
  obtain ⟨G,hg,model⟩ := cubicTest.sound s r.a.subcubic tested h
  exact rem20_done hg K r model

theorem no21_checked : No21Input :=
  no21_of_guard (guard (deny_list direct20_verified) (deny_list swap20_verified)
    (deny_list push20_verified) (deny_list arc20_verified))

#print axioms no21_checked
end Tables

/-- There is no realizable critical progression system at order 67. -/
theorem no_critical67 : ¬ ∃ F : Finset ℝ, Critical67 F :=
  no_critical_of_inputs Tables.psi_checked Tables.no21_checked Tables.small_checked

/-- Both bounds for the order-67 problem with doubles counted. -/
theorem exact67 : Chain.Exact 67 38 := PA757.exact67_iff.mpr no_critical67

/-- Every eligible set of 67 reals contains a Sidon subset of exactly 38 points. -/
theorem sidon38 (F : Finset ℝ) (hf : Is45 (F : Set ℝ)) (hn : F.card = 67) :
    ∃ T : Finset ℝ, T ⊆ F ∧ T.card = 38 ∧ IsSidon (T : Set ℝ) :=
  exact_choice exact67 F hf hn

#print Is45
#print IsSidon
#print Chain.Exact
#print Chain.Upper
#print Critical67
#check @PA757.exact67_iff
#check @no_critical67
#check @exact67
#check @sidon38
#print axioms no_critical67
#print axioms exact67
#print axioms sidon38
end PA757.Review
