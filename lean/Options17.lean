import Trio17
/- Four-link matching on the nine known contact positions. No symmetry assumption on a root or on its partners.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

def pool (V : Row) (G : Grid) := V.flatMap fun i =>
  (V.filter fun j => decide (i < j) && openPair G i j).map fun j => [i,j]

def frame17 : Grid := [[0,1,2],[10,11,12],[13,14,15]]
def start17 (G : Grid) := [[10,11,12],[13,14,15]] ++ G
def pool17 := pool [0,1,2,10,11,12,13,14,15] frame17
def raisedList : List Grid := highAtoms.flatMap fun G =>
  (choices 4 pool17).map fun E => start17 G ++ cone 16 E

theorem candidate {V : Row} {i j n : ℕ} (hi : i ∈ V) (hj : j ∈ V)
    (ne : f i ≠ f j) (free : ¬ Share (build f G) (f i) (f j)) :
    ({f n,f i,f j}:link) ∈ build f (cone n (pool V G)) := by
  have one {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (lt : i < j)
      (no : ¬ Share (build f G) (f i) (f j)) :
      ({f n,f i,f j}:link) ∈ build f (cone n (pool V G)) := by
    refine cone_mem.mpr ⟨[i,j],List.mem_flatMap.mpr ⟨i,hi,
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,(Bool.and_eq_true ..).mpr
        ⟨decide_eq_true lt,?_⟩⟩,rfl⟩⟩,by simp⟩
    apply List.all_eq_true.mpr
    intro e he
    by_cases h : i ∈ e
    · have nj : j ∉ e := fun k => no ⟨put f e,build_mem.mpr ⟨e,he,rfl⟩,
        put_mem.mpr ⟨i,h,rfl⟩,put_mem.mpr ⟨j,k,rfl⟩⟩
      simp [nj]
    simp [h]
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg f e)) with h|h
  · exact one hi hj h free
  rw [Finset.pair_comm (f i)]
  exact one hj hi h (fun s => free s.symm)

theorem pool17_mem (hv : verts D ⊆ verts (build f frame17)) (sub : build f frame17 ⊆ F)
    (d : Demands F D) (he : e ∈ D) : insert (f 16) e ∈ build f (cone 16 pool17) := by
  have assign : ∀ w ∈ e, ∃ i ∈ [0,1,2,10,11,12,13,14,15], f i = w := by
    intro w hw
    obtain ⟨t,ht,wt⟩ := in_verts_iff.mp (hv (mem_verts_of_mem he hw))
    obtain ⟨r,hr,rfl⟩ := build_mem.mp ht
    obtain ⟨i,hi,eq⟩ := put_mem.mp wt
    refine ⟨i,?_,eq⟩
    simp [frame17] at hr
    rcases hr with rfl|rfl|rfl <;> simp at hi ⊢ <;> omega
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp (d.pairs e he)
  have hu : u ∈ e := by simp [eq]
  have hv' : v ∈ e := by simp [eq]
  obtain ⟨i,hi,rfl⟩ := assign u hu
  obtain ⟨j,hj,rfl⟩ := assign v hv'
  rw [eq]
  apply candidate hi hj ne
  rintro ⟨t,ht,ti,tj⟩
  exact d.free _ he _ hu _ hv' (adj_iff_incident.mpr ⟨ne,t,sub ht,ti,tj⟩)

theorem raise_chart (h : Raised H F D x) (v : (verts F).card = 16)
    (cnt : (H \ F).card = 4) (hg : G ∈ highAtoms)
    (eq : F = build f (start17 G)) (fx : f 16 = x) (hv : verts D ⊆ verts (build f frame17))
    (sub : build f frame17 ⊆ F) : Shown raisedList H := by
  have sm : bounded 16 (start17 G) := by
    simp only [highAtoms,atomTens,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl <;> decide
  have c := chart eq sm v.ge
  have miss : ∀ i < 16, f i ≠ f 16 := fun i hi e => h.fresh ((e.trans fx) ▸ c.vert hi)
  have sb : H \ F ⊆ build f (cone 16 pool17) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := h.all _ (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2
    rw [← fx]
    exact pool17_mem hv sub h.s hp
  obtain ⟨L,hl,ef⟩ := choices_full (h.adm.ha.mono Finset.sdiff_subset) sb miss (by decide) cnt
  refine ⟨_,List.mem_flatMap.mpr ⟨G,hg,List.mem_map.mpr ⟨L,hl,rfl⟩⟩,f,?_⟩
  rw [build_append,← eq,← ef,Finset.union_comm,Finset.sdiff_union_of_subset h.sub]

#print axioms raise_chart
end PA757.Review.Tables
