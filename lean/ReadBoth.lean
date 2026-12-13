import ArcModel
/- Compatible choices in a small component are ruled out by concrete minimum covers.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

theorem reading_of {n m t : ℕ} {lib : List Mini} {rows : List Grid} (v : Vector A n m t)
    (h : lib.all (auditMini n m t) ∧ lib.map Mini.grid = rows)
    (l : Shown rows A) : ∃ s ∈ lib, s.n = n ∧ ∃ f, Reading A s f := by
  obtain ⟨G,hg,u⟩ := l
  rw [← h.2] at hg
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  have p := List.all_eq_true.mp h.1 s hs
  simp only [auditMini,SmallBook,Bool.and_eq_true,beq_iff_eq] at p
  obtain ⟨⟨⟨hn,ht⟩,len⟩,b,cov⟩ := p
  obtain ⟨f,c⟩ := u.chart b (hn.trans v.verts.symm).le
  exact ⟨s,hs,hn,f,c,len.trans v.edges.symm,cov,(ht.trans v.cover.symm).le⟩

theorem read8 (a : RowPair A) (v : Vector A 8 5 3) :
    ∃ s ∈ small8, s.n = 8 ∧ ∃ f, Reading A s f :=
  reading_of v eight_test (Octet.proved ⟨a.a,a.c,v⟩)

theorem read10 (a : RowPair A) (v : Vector A 10 7 4) :
    ∃ s ∈ small10, s.n = 10 ∧ ∃ f, Reading A s f :=
  reading_of v ten_test (atom_charts a.a a.c (local_checked.ten_is a.a a.c v (.inr a.pair)))

structure BothRead (A B : sys) (s t : Mini) (f g : ℕ → ℝ) : Prop where
  mem : (s,t) ∈ sidePairs
  left : Reading A s f
  right : Reading B t g
  n : s.n + t.n = 18

theorem readBoth (a : RowPair A) (b : RowPair B) (v : EightTen A B) :
    ∃ s t f g, BothRead A B s t f g := by
  rcases v with ⟨p,q⟩|⟨p,q⟩
  · obtain ⟨s,hs,ns,f,u⟩ := read8 a p
    obtain ⟨t,ht,nt,g,w⟩ := read10 b q
    exact ⟨s,t,f,g,List.mem_append_left _ (List.mem_product.mpr ⟨hs,ht⟩),u,w,by omega⟩
  obtain ⟨s,hs,ns,f,u⟩ := read10 a p
  obtain ⟨t,ht,nt,g,w⟩ := read8 b q
  exact ⟨s,t,f,g,List.mem_append_right _ (List.mem_product.mpr ⟨hs,ht⟩),u,w,by omega⟩

def SplitBad (A B : sys) (z x p : ℝ) :=
  (p ∈ verts A ∧ deg A p ≤ 2 ∧ Incomp A z p) ∨
  (p ∈ verts B ∧ deg B p ≤ 2 ∧ Incomp B x p)

noncomputable def combine (n : ℕ) (f g : ℕ → ℝ) (u v : ℝ) (k : ℕ) :=
  if k = 18 then u else if k = 19 then v else if k < n then f k else g (k-n)

@[simp] theorem combine_u : combine n f g u v 18 = u := rfl
@[simp] theorem combine_v : combine n f g u v 19 = v := rfl

namespace BothRead
variable (c : BothRead A B s t f g)
include c

theorem fst (u v : ℝ) (hk : k < s.n) : combine s.n f g u v k = f k := by
  have := c.n
  simp [combine,hk,show k ≠ 18 by omega,show k ≠ 19 by omega]

theorem snd (u v : ℝ) (hk : k < t.n) : combine s.n f g u v (s.n+k) = g k := by
  have := c.n
  simp [combine,show s.n+k ≠ 18 by omega,show s.n+k ≠ 19 by omega]

theorem old (u v : ℝ) : build (combine s.n f g u v) s.grid = A :=
  (build_congr c.left.c.small (fun _ h => c.fst u v h)).trans c.left.c.eq.symm

theorem right_old (u v : ℝ) :
    build (combine s.n f g u v) (rename (s.n+·) t.grid) = B := by
  rw [build_rename,c.right.c.eq]
  exact build_congr c.right.c.small (fun _ h => c.snd u v h)

theorem name (u v : ℝ) (hk : k < s.n) (hl : l < t.n) (bad : SplitBad A B (f k) (g l) p) :
    ∃ i ∈ combined s t k l, combine s.n f g u v i = p := by
  rcases bad with ⟨h,d,b⟩|⟨h,d,b⟩
  · obtain ⟨i,hi,sm,rfl⟩ := c.left.poor hk h d b
    exact ⟨i,List.mem_append_left _ hi,c.fst u v sm⟩
  obtain ⟨i,hi,sm,rfl⟩ := c.right.poor hl h d b
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,hi,rfl⟩),c.snd u v sm⟩
end BothRead

#print axioms readBoth
#print axioms BothRead.name
end PA757.Review.Tables
