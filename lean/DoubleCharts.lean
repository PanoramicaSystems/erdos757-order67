import CubicNotes
/- Two ways to assemble rooted tens. The unshifted labels 20 and 21 are the two removed points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

def crossGrid (G G' : Grid) (t : ℕ × ℕ × ℕ) (h : ℕ × ℕ) (k : ℕ) : Grid :=
  [20,21,t.1] :: [20,t.2.1,10+h.1] :: [k,t.2.2,10+h.2] :: (G ++ rename (10+·) G')

def swapGrid (G G' : Grid) (t : ℕ × ℕ × ℕ) (h : ℕ × ℕ) : Grid :=
  [0,20,21] :: [20,h.1,10+t.2.1] :: [21,h.2,10+t.2.2] :: [1,2,10+t.1] ::
    (G.tail ++ rename (10+·) G')

def crossList : List Grid :=
  atomTens.flatMap fun G => atomTens.flatMap fun G' =>
    Tables.visits.flatMap fun t => arms.flatMap fun h => [20,21].map fun k => crossGrid G G' t h k

def swapList : List Grid :=
  atomTens.flatMap fun G => atomTens.flatMap fun G' =>
    Tables.visits.flatMap fun t => [(1,2),(2,1)].map fun h => swapGrid G G' t h

noncomputable def side (f g : ℕ → ℝ) (x y : ℝ) (i : ℕ) :=
  if i < 10 then f i else if i < 20 then g (i-10) else if i = 20 then x else y

@[simp] theorem side_l {k : ℕ} (h : k < 10) : side f g x y k = f k := by simp [side,h]
@[simp] theorem side_r {k : ℕ} (h : k < 10) : side f g x y (10+k) = g k := by
  simp [side,show 10+k < 20 by omega]
@[simp] theorem side_x : side f g x y 20 = x := by simp [side]
@[simp] theorem side_y : side f g x y 21 = y := by simp [side]

theorem Label.left (c : Label H G f) (g : ℕ → ℝ) (x y : ℝ) :
    build (side f g x y) G = H :=
  (build_congr c.small (fun _ h => side_l h)).trans c.eq.symm

theorem Label.right (c : Label H G g) (f : ℕ → ℝ) (x y : ℝ) :
    build (side f g x y) (rename (10+·) G) = H := by
  rw [build_rename,c.eq]
  exact build_congr c.small (fun _ h => side_r h)

def bottom (G : Grid) := G.tail.all fun e => e.all fun i => decide (0 < i ∧ i < 10)

theorem Label.lower (c : Label H G f) (hg : G ∈ highAtoms) (g : ℕ → ℝ)
    (small : ∀ i, 0 < i → i < 10 → g i = f i) :
    build g G.tail = H.erase {f 0,f 1,f 2} := by
  have s : bottom G ∧ G = [0,1,2] :: G.tail := by
    simp only [highAtoms,atomTens,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl <;> decide
  have b : build g G.tail = build f G.tail := by
    apply congrArg List.toFinset
    apply List.map_congr_left
    intro r hr
    apply congrArg List.toFinset
    apply List.map_congr_left
    intro k hk
    have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp s.1 r hr) k hk)
    exact small k this.1 this.2
  have hn := c.nd c.rows
  rw [s.2,List.map_cons,List.nodup_cons] at hn
  have no : ({f 0,f 1,f 2}:link) ∉ build f G.tail := by simpa [build] using hn.1
  have eq := c.eq
  rw [s.2,build_cons] at eq
  rw [b,eq]
  simp [no]

theorem Label.poles (c : Label H G f) (dq : deg H q = 1) (e : ({i,j,q}:link) ∈ H)
    (a : InA H) : q = f 0 ∧ (i = f 1 ∧ j = f 2 ∨ i = f 2 ∧ j = f 1) := by
  have eq := c.uniq _ c.leaf _ (Eligible.leaf dq)
  subst q
  obtain ⟨ij,iq,jq⟩ := triple_ne a.1 e
  have ri := c.corners ⟨_,e,by simp,by simp⟩ iq
  have rj := c.corners ⟨_,e,by simp,by simp⟩ jq
  exact ⟨rfl,by grind⟩

#print axioms Label.poles
#print axioms Label.lower
end PA757.Review.Tables
