import Large
/- Exact interfaces for the subcubic and sparse inputs at order 67.
   The assumptions below are predicates, not additional Lean axioms.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 Erdos757EightFifteenths
namespace PA757.Review
variable {H K : System ℝ}

/-- The two paper conclusions of Subcubic §7 used in High §3. -/
def SubcubicInput : Prop :=
  ∀ H : System ℝ, InA H → Subcubic H → Noncubic H → CutFree H → H.card ≤ 65 →
  Num.chamber (verts H).card H.card (tau H) ∧
  Num.leafBound (verts H).card H.card (tau H) (leaves H).card

/-- The separate finite exclusion at 21. -/
def No21Input : Prop :=
  ∀ H : System ℝ, InA H → Subcubic H → CutFree H →
  (verts H).card = 21 → H.card = 18 → tau H = 9 → False

def TightData (H : System ℝ) : Prop :=
  Num.tightRows (verts H).card H.card (tau H) ∧
    ((∃ f, deg H f = 1) → (verts H).card = 3 ∨ (verts H).card = 10)

def TightThrough (k : ℕ) : Prop :=
  ∀ K : System ℝ, Admissible K → Connected K → slack K = 0 → (verts K).card ≤ k →
    TightData K

theorem size_input (ht : TightThrough 67) : TightSizeInput := by
  intro K a c h b
  have hr := (ht K a c b h).1
  unfold Num.tightRows at hr
  omega
theorem leaf_input (ht : TightThrough 67) : TightLeafInput :=
  fun K a c h b => (ht K a c b h).2

theorem u_bound (a : Admissible H) (c : Connected H) (d : Subcubic H)
    (b : slack H ≤ 1) :
    ((verts H).card : ℤ) - H.card ≤ 4 + 3*slack H := by
  have cf := cut_free a.ha a.hs b c
  have h := subcubic_bound H a.ha d (noncubic_of_sparse a.ha a.hs c.1) cf
  unfold U at h
  rw [c.ncomp_eq_one a.ha] at h
  unfold slack
  omega

theorem size_lower (a : Admissible H) (c : Connected H) (b : slack H ≤ 1)
    (hm : 1 < H.card) : 9*((verts H).card : ℤ) - 9*H.card ≤ 4*(verts H).card := by
  have := leaf_deficit a
  have := leaf_count a c b hm
  omega

theorem connected_size (a : Admissible H) (c : Connected H) (b : slack H ≤ 1) :
    2*((verts H).card : ℤ) - 2*H.card - 1 ≤ (verts H).card := by
  by_cases h : 1 < H.card
  · have := size_lower a c b h
    omega
  have hpos := c.1.card_pos
  obtain ⟨e,h⟩ := Finset.card_eq_one.mp (show H.card = 1 by omega)
  have h3 := a.ha.1.card3 e (by rw [h]; simp)
  rw [h,verts_singleton,h3,Finset.card_singleton]
  norm_num

theorem subcubic_tight (hp : SubcubicInput) (h21 : No21Input)
    (a : Admissible H) (c : Connected H) (b : slack H = 0) (d : Subcubic H)
    (hn : (verts H).card ≤ 67) : TightData H := by
  have r := sparse_count a.ha a.hs c.1
  have u := u_bound a c d (by omega)
  have cf := cut_free a.ha a.hs (by omega) c
  obtain ⟨ch,lf⟩ := hp H a.ha d (noncubic_of_sparse a.ha a.hs c.1) cf (by omega)
  have low := connected_size a c (by omega)
  have rows := Num.tight_parameters (n := (verts H).card) (m := H.card) (t := tau H)
    (by omega) (by omega) (by omega) b ch
    (fun h1 h2 h3 => h21 H a.ha d cf (by omega) (by omega) (by omega))
  refine ⟨rows,?_⟩
  rintro ⟨f,hf⟩
  have hl : f ∈ leaves H := Finset.mem_filter.mpr ⟨mem_verts_of_deg_pos (by omega),hf⟩
  have := Finset.card_pos.mpr (show (leaves H).Nonempty from ⟨_,hl⟩)
  have := Num.tight_leaf rows lf (by omega)
  omega

theorem subcubic_positive (hp : SubcubicInput) (a : Admissible H)
    (c : Connected H) (b : slack H = 1) (d : Subcubic H)
    (hn : (verts H).card ≤ 67) : WeightBound H := by
  have r := sparse_count a.ha a.hs c.1
  have u := u_bound a c d b.le
  have cf := cut_free a.ha a.hs b.le c
  obtain ⟨ch,lf⟩ := hp H a.ha d (noncubic_of_sparse a.ha a.hs c.1) cf (by omega)
  have hm := not_single a.ha b
  have hsize := size_lower a c b.le hm
  have hdef := clean_deficit a c b.le hm d
  have hsub := Finset.card_le_card (clean_sub (H:=H))
  have lf' : Num.leafBound (verts H).card H.card (tau H) (clean H).card := by
    intro hz hL
    obtain ⟨h,hl⟩ := lf hz (by omega)
    exact ⟨h,fun he => by have := hl he; omega⟩
  exact Num.positive_weight (by omega) (by omega) (by omega) b ch (by omega) lf'

theorem subcubic_exclusion (hp : SubcubicInput) {F : Finset ℝ} (h : Critical67 F) :
    ¬ Subcubic (apEdges F) := by
  intro d
  obtain ⟨h45,h67,hv,hc,hm,ht,_⟩ := h
  have a := ap_admissible h45
  have c := connected_of_ncomp a.ha hc
  have b : slack (apEdges F) = 1 := by unfold slack; rw [hv,h67,hm,ht]; norm_num
  have hrow := subcubic_positive hp a c b d (by rw [hv,h67])
  have hi := hrow.1
  rw [hv,h67,hm] at hi
  unfold Num.w at hi
  omega

/-- At the end of independent deletion the positive component already
    satisfies all the arithmetic needed for the extension charges. -/
theorem initial67 (hp : SubcubicInput) {F : Finset ℝ} (h : Critical67 F) :
    ∃ I, FullHigh (apEdges F) I ∧ I.Nonempty ∧
      Subcubic (del (apEdges F) I) ∧
      ∃ P ∈ comps (del (apEdges F) I), slack P = 1 ∧ WeightBound P ∧
        ∀ Q ∈ comps (del (apEdges F) I), Q ≠ P → slack Q = 0 := by
  obtain ⟨I,hi,hd,all⟩ := simultaneous67 h
  obtain ⟨_,_,v,_,_,_,_,P,hp',bp,rest⟩ := all I (Finset.Subset.refl _)
  have a := (ap_admissible h.1).sub (del_subset (apEdges F) I)
  have sub := (isClosedIn_of_mem_comps hp').1
  have hm := Finset.card_le_card (verts_mono sub)
  have w := subcubic_positive hp (a.sub sub) (connected_component a.ha hp') bp
    (fun x => (deg_mono sub x).trans (hd x)) (by omega)
  refine ⟨I,hi,?_,hd,P,hp',bp,w,rest⟩
  by_contra! he
  simp [he,del] at hd
  exact subcubic_exclusion hp h hd

#check @subcubic_exclusion
#print axioms subcubic_exclusion
#print axioms subcubic_tight
#check @initial67
#print axioms initial67
end PA757.Review
