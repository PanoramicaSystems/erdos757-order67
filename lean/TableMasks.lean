import RestoreGrid
/- Kernel arithmetic for subsets, relabellings and small covers.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def mask : Row → ℕ
  | [] => 0
  | i :: e => 2^i ||| mask e
def hasRow (G : Grid) (e : Row) := (G.map mask).contains (mask e)
def includes (G L : Grid) := L.all (hasRow G)
def entry (p : Row) (i : ℕ) : ℕ := p[i]?.getD 0

theorem mask_bit : (mask e).testBit i = true ↔ i ∈ e := by
  induction e with
  | nil => simp [mask]
  | cons x e ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a:=x) (b:=i)]

theorem mask_same (h : mask e = mask r) : put f e = put f r := by
  have m : ∀ i, i ∈ e ↔ i ∈ r := by intro i;rw [← mask_bit,← mask_bit,h]
  ext x
  simp only [put_mem,m]

theorem hasRow.sound (h : hasRow G e) : put f e ∈ build f G := by
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  exact build_mem.mpr ⟨r,hr,mask_same eq⟩

theorem includes.sound (h : includes G L) : build f L ⊆ build f G := by
  intro u hu
  obtain ⟨e,he,rfl⟩ := build_mem.mp hu
  exact hasRow.sound (List.all_eq_true.mp h e he)

theorem bit_nonempty {a : ℕ} (h : a ≠ 0) : ∃ i, a.testBit i = true := ⟨_,Nat.testBit_log2 h⟩

theorem bits_meet (h : mask e &&& mask r ≠ 0) : (put f e ∩ put f r).Nonempty := by
  obtain ⟨i,hi⟩ := bit_nonempty h
  simp only [Nat.testBit_and,Bool.and_eq_true,mask_bit] at hi
  exact ⟨f i,Finset.mem_inter.mpr ⟨put_mem.mpr ⟨i,hi.1,rfl⟩,put_mem.mpr ⟨i,hi.2,rfl⟩⟩⟩

def covers (G : Grid) (w : Row) := G.all fun e => mask e &&& mask w != 0

theorem covers.sound (eq : H = build f G) (h : covers G w) : IsTransversal H (put f w) := by
  intro u hu
  rw [eq] at hu
  obtain ⟨e,he,rfl⟩ := build_mem.mp hu
  exact bits_meet (bne_iff_ne.mp (List.all_eq_true.mp h e he))

theorem put_size (f : ℕ → ℝ) (w : Row) : (put f w).card ≤ w.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map ..)
theorem build_size (f : ℕ → ℝ) (G : Grid) : (build f G).card ≤ G.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map ..)

def relabels (G L : Grid) (p : Row) :=
  includes (rename (entry p) L) G

theorem relabels.sound (eq : H = build f G) (h : relabels G L w) (size : L.length ≤ H.card) :
    Model L H := by
  refine ⟨f ∘ entry w,Finset.eq_of_subset_of_card_le ?_ ((build_size _ _).trans size)⟩
  rw [eq,← build_rename]
  exact includes.sound h

def smallCover (G : Grid) (t : ℕ) (w : Row) := decide (w.length < t) && covers G w

theorem smallCover.deny (eq : H = build f G) (h : smallCover G t w) (s : t ≤ tau H) :
    False := by
  obtain ⟨q,hw⟩ := (Bool.and_eq_true ..).mp h
  exact (not_lt_of_ge (s.trans ((tau_le_card (covers.sound eq hw)).trans (put_size ..)))) (of_decide_eq_true q)

#print axioms relabels.sound
#print axioms smallCover.deny
end PA757.Review.Tables
