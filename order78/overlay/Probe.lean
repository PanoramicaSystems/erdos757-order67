import Close22
import Bridge757

/- Private trial. The statements below require the proposed edits in the isolated
   Lean project. No conclusion is certified until the trial and its imports check. -/
open E757 PA757.Review.Psi PA757.Four Erdos757EightFifteenths
namespace PA757.Review.Tables

theorem trial_prior (M : ℕ) : Prior M :=
  no_challenge.outer local_checked

theorem trial_unrestricted (H : sys) (a : Allowed H) (c : CutFree H) :
    0 ≤ val H ∧ Num.chamber (verts H).card H.card (tau H) ∧
      Num.leafBound (verts H).card H.card (tau H) (leaves H).card := by
  have he : Prior (H.card + 3) := trial_prior _
  have pos := he H a c (by omega)
  refine ⟨pos, ⟨?_, ?_⟩, he.low_leaf local_checked a c (by omega)⟩
  · rw [val_z] at pos
    omega
  intro z s
  have v := val_z H
  have := (no_challenge.inner local_checked he a c (by omega) (by omega) s).chamber
  omega

theorem trial_shape (H : sys) (a : Allowed H) (c : CutFree H)
    (v : val H ≤ 17) (s : S H < 0) : Target H :=
  no_challenge.inner local_checked (trial_prior (H.card + 3)) a c (by omega) v s

theorem trial_cut_free : PA757.Pilot.CutFreeClaim := by
  intro H a hs c
  have z := (trial_unrestricted H a c).2.1.1
  unfold Num.z at z
  have := sparse_count a.inA hs c.1
  unfold PA757.Pilot.Good73
  omega

theorem trial_sidon {F : Finset ℝ} (h : Is45 (F : Set ℝ))
    (ne : F.Nonempty) (d : Subcubic (apEdges F)) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧
      40 * F.card + 20 ≤ 73 * S.card := by
  exact PA757.Pilot.sidon_of_cut_free trial_cut_free h ne d
end PA757.Review.Tables

#print Erdos757EightFifteenths.Is45
#print Erdos757EightFifteenths.IsSidon
#print Erdos757EightFifteenths.apEdges
#print PA757.Subcubic
#print PA757.Review.Psi.Prior
#check @PA757.Review.Tables.trial_shape
#check @PA757.Review.Tables.trial_cut_free
#check @PA757.Review.Tables.trial_sidon
#print axioms PA757.Review.Tables.trial_prior
#print axioms PA757.Review.Tables.trial_unrestricted
#print axioms PA757.Review.Tables.trial_shape
#print axioms PA757.Review.Tables.trial_cut_free
#print axioms PA757.Review.Tables.trial_sidon
