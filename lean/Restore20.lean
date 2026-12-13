import GridMini
/- The four reverse moves at order 21. Each list is complete for its corresponding trace.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}
variable {r' : Row} {log : Grid} {p : link} {marks : ℝ → ℕ}

def sidePairs := small8.product small10 ++ small10.product small8

def picks (w : Row) := w.flatMap fun i => (w.filter fun j => j != i).map (i,·)

def combined (a b : Mini) (z x : ℕ) := a.poor z ++ (b.poor x).map (a.n + ·)

def direct20Grid (a b : Mini) (z x y i j : ℕ) :=
  [18,19,z] :: [18,i,j] :: [18,y,a.n+x] :: (a.grid ++ rename (a.n+·) b.grid)

def direct20Rows (a b : Mini) :=
  a.hubs.flatMap fun z => b.hubs.flatMap fun x => (a.poor z).flatMap fun y =>
    (picks (combined a b z x)).map fun t => direct20Grid a b z x y t.1 t.2

def direct20List := sidePairs.flatMap fun t => direct20Rows t.1 t.2

def poles8or10 (a : Mini) (z : ℕ) :=
  (picks (List.range a.n)).filter fun t => occ a.grid z == 1 && hasRow a.grid [t.1,t.2,z]

def options20 (a b : Mini) (z x i j : ℕ) :=
  picks ((combined a b z x).filter fun q => q != i && q != j && q != z)

def swap20Grid (a b : Mini) (z x i j p q : ℕ) : Grid :=
  [z,18,19] :: [18,i,p] :: [19,j,q] :: [i,j,a.n+x] ::
    (omitLabel a.grid z ++ rename (a.n+·) b.grid)

def swap20Rows (a b : Mini) :=
  a.hubs.flatMap fun z => b.hubs.flatMap fun x => (poles8or10 a z).flatMap fun t =>
    (options20 a b z x t.1 t.2).map fun u => swap20Grid a b z x t.1 t.2 u.1 u.2

def swap20List := sidePairs.flatMap fun t => swap20Rows t.1 t.2

def pushed (G : Grid) (e : Row) :=
  (requests (G.erase e) 17 true).filter fun r => hitCols (deletionBook G e) r == 0

def push20Grid (G : Grid) (e u v : Row) :=
  [17,18,19] :: (18 :: u) :: (19 :: v) :: G.erase e

def push20Rows (G : Grid) := G.flatMap fun e =>
  (pushed G e).flatMap fun u => (pushed G e).map fun v => push20Grid G e u v

def push20List := six17.flatMap push20Rows

def twoAt (G : Grid) (i : ℕ) := G.filter fun e => e.contains i

def arc20Grid (G : Grid) (e : Row) (i p t : ℕ) :=
  [i,18,t] :: [17,18,19] :: [i,17,p] :: e :: omitLabel G i

def arc20Rows (G : Grid) :=
  ((List.range 17).filter fun i => decide (occ G i ≤ 2)).flatMap fun i =>
    (twoAt G i).flatMap fun e => ((twoAt G i).filter fun r => r != e).flatMap fun r =>
      (picks (r.erase i)).map fun t => arc20Grid G e i t.1 t.2

def arc20List := six17.flatMap arc20Rows

theorem mem_picks {w : Row} (hi : i ∈ w) (hj : j ∈ w) (ne : i ≠ j) :
    (i,j) ∈ picks w :=
  List.mem_flatMap.mpr ⟨_,hi,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨hj,bne_iff_ne.mpr ne.symm⟩,rfl⟩⟩

#print axioms mem_picks
end PA757.Review.Tables
