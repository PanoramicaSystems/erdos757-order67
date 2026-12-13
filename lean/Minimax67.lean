import Statement67
/- Independent statement audit for the numerical minimax, with absolute distances
   and equality of two finite cardinalities. Ada Folio & Andre N., Pan Arabica Systems. -/
noncomputable section
namespace Check67
open PA757.Review

def lengths (B : Finset ℝ) : Finset ℝ :=
  ((B.product B).filter (fun p => p.1 ≠ p.2)).image (fun p => |p.1 - p.2|)

def eligible (A : Finset ℝ) : Prop :=
  A.card = 67 ∧ ∀ B ∈ A.powersetCard 4, 5 ≤ (lengths B).card

def pairs (T : Finset ℝ) :=
  (T.product T).filter (fun p => p.1 ≤ p.2)

def collisionFree (T : Finset ℝ) : Prop :=
  ((pairs T).image (fun p => p.1 + p.2)).card = (pairs T).card

open scoped Classical
def best (A : Finset ℝ) : ℕ :=
  (A.powerset.filter collisionFree).sup Finset.card

def outcomes : Set ℕ := {k | ∃ A : Finset ℝ, eligible A ∧ best A = k}
def f67 : ℕ := sInf outcomes

theorem absolute_distances (B : Finset ℝ) : lengths B = distances B := by
  ext x
  simp only [lengths, distances, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hab,ne⟩,rfl⟩
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    change a ≠ b at ne
    rcases lt_or_gt_of_ne ne with ab | ba
    · exact ⟨a,ha,b,⟨hb,ab⟩,(abs_of_neg (sub_neg.mpr ab) |>.trans (neg_sub a b)).symm⟩
    · exact ⟨b,hb,a,⟨ha,ba⟩,(abs_of_pos (sub_pos.mpr ba)).symm⟩
  · rintro ⟨a,ha,b,⟨hb,ab⟩,rfl⟩
    exact ⟨(b,a),⟨Finset.mem_product.mpr ⟨hb,ha⟩,ab.ne'⟩,abs_of_pos (sub_pos.mpr ab)⟩

theorem inputs (A : Finset ℝ) : eligible A ↔ A.card = 67 ∧ fiveOnFour A := by
  simp only [eligible, Finset.mem_powersetCard, absolute_distances, fiveOnFour, and_imp]

theorem sums (T : Finset ℝ) : collisionFree T ↔ uniqueSums T := by
  rw [collisionFree, Finset.card_image_iff]
  constructor
  · intro inj a ha b hb c hc d hd ab cd e
    have eq : (a,b) = (c,d) := inj
      (show (a,b) ∈ pairs T from Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ab⟩)
      (show (c,d) ∈ pairs T from Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hd⟩,cd⟩) e
    exact Prod.mk.inj eq
  · rintro h ⟨a,b⟩ hab ⟨c,d⟩ hcd e
    obtain ⟨f,ab⟩ := Finset.mem_filter.mp hab
    obtain ⟨g,cd⟩ := Finset.mem_filter.mp hcd
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp f
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp g
    obtain ⟨p,q⟩ := h a ha b hb c hc d hd ab cd e
    exact Prod.ext p q

theorem guarantee {A : Finset ℝ} (h : eligible A) : 38 ≤ best A := by
  obtain ⟨n,c⟩ := (inputs A).mp h
  obtain ⟨T,t,v,s⟩ := sharp67.1 A c n
  unfold best
  rw [← v]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr t,(sums T).mpr s⟩)

theorem achieved : 38 ∈ outcomes := by
  obtain ⟨A,c,n,u⟩ := sharp67.2
  have h := (inputs A).mpr ⟨n,c⟩
  refine ⟨A,h,le_antisymm ?_ (guarantee h)⟩
  unfold best
  apply Finset.sup_le
  intro T t
  obtain ⟨b,q⟩ := Finset.mem_filter.mp t
  exact u T (Finset.mem_powerset.mp b) ((sums T).mp q)

theorem value : f67 = 38 := by
  unfold f67
  refine le_antisymm (Nat.sInf_le achieved) ?_
  obtain ⟨A,h,r⟩ := Nat.sInf_mem (show outcomes.Nonempty from ⟨38,achieved⟩)
  exact r ▸ guarantee h

#print lengths
#print eligible
#print pairs
#print collisionFree
#print best
#print outcomes
#print f67
#check @value
#print axioms value
end Check67
