import TableTwo
/- A certificate discharges the indicated local and tight-system duties for one labelled model.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

structure Record where
  words : Row
  exceptions : Grid
  index : ℕ
  blocks : Grid
  corners : Blocks

def localPass (n : ℕ) (G : Grid) (s : Record) :=
  leafCert n G s.index s.blocks &&
  (decide (n ≤ s.index) || (List.range n).any (fun i => decide (3 < occ G i)) || reviewed n G true s.words []) &&
  goodPairs n G s.words (n == 10) &&
  (n != 22 || decide (n ≤ s.index) || cornerTest n G s.index s.corners)

def tightPass (n : ℕ) (G : Grid) (s : Record) :=
  reviewed n G false s.words s.exceptions &&
  pair32 n G s.words &&
  (n != 17 || (List.range n).all (fun i => occ G i != 1))

def pass (n m t : ℕ) (G : Grid) (s : Record) :=
  bounded n G && G.length == m && decide (n ≤ s.words.length) && book n t G s.words &&
  (n == 17 || localPass n G s) &&
  (n == 22 || tightPass n G s)

structure Facts (H : sys) (n : ℕ) : Prop where
  leaf : n ≠ 17 → LeavesOK H
  hit : n ≠ 17 → Subcubic H → (∃ x, deg H x = 1) → TrioOK H
  close : n ≠ 17 → CloseOK H
  ten : n = 10 → TenOK H
  corner : n = 22 → CornerOK H
  pqr : n ≠ 22 → PQR H
  p32 : n ≠ 22 → P32 H
  none : n = 17 → ∀ x, deg H x ≠ 1

def Proved (n m t : ℕ) (G : Grid) := ∀ H, Vector H n m t → Model G H → Facts H n

theorem pass.sound {s : Record} (p : pass n m t G s) : Proved n m t G := by
  intro H v model
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨bd,sz⟩,len⟩,book⟩,loc⟩,tight⟩ := p
  obtain ⟨f,c⟩ := model.chart bd v.verts.ge
  have m := sz.trans v.edges.symm
  have q : n ≠ 17 → LeavesOK H ∧ (Subcubic H → (∃ x, deg H x = 1) → n > s.index ∧ TrioOK H) ∧
      CloseOK H ∧ (n = 10 → TenOK H) ∧ (n = 22 → CornerOK H) := by
    intro ne
    have ok := loc.resolve_left ne
    simp only [localPass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    obtain ⟨⟨⟨leaf,tr⟩,prs⟩,cor⟩ := ok
    have at' : onlyAt n G s.index s.blocks := ((Bool.and_eq_true ..).mp leaf).1
    have size : ∀ {x}, deg H x = 1 → s.index < n :=
      fun dx => (onlyAt.point (c.slice m) at' (Eligible.leaf dx)).2
    obtain ⟨cl,ten⟩ := goodPairs.sound c m book v.cover.ge prs
    refine ⟨leafCert.sound (c.slice m) leaf,?_,cl,fun eq => ten (by simp [eq]),?_⟩
    · rintro sub ⟨x,dx⟩
      refine ⟨size dx,reviewed.local_ok c m book v.cover.ge len (tr.resolve_left ?_)⟩
      rintro (le|high)
      · exact (not_le.mpr (size dx)) le
      obtain ⟨i,hi,lt⟩ := List.any_eq_true.mp high
      have := sub (f i)
      rw [c.degree m (List.mem_range.mp hi)] at this
      exact (not_lt.mpr this) (of_decide_eq_true lt)
    intro nn x y sh dx dy
    have := size dx
    have ok := cor.resolve_left (by omega)
    exact cornerTest.sound c m at' ok x y sh dx dy
  have r : n ≠ 22 → PQR H ∧ P32 H ∧ (n = 17 → ∀ x, deg H x ≠ 1) := by
    intro ne
    have ok := tight.resolve_left ne
    simp only [tightPass,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨tri,pr⟩,leaf⟩ := ok
    refine ⟨reviewed.pqr c m book v.cover.ge len tri,
      pair32.sound c m v.verts.symm book v.cover.ge pr,?_⟩
    intro nn x dx
    obtain ⟨i,hi,rfl⟩ := c.point (mem_verts_of_deg_pos (by rw [dx];decide))
    have := List.all_eq_true.mp (leaf.resolve_left (by omega)) i (List.mem_range.mpr hi)
    exact bne_iff_ne.mp this ((c.degree m hi).symm.trans dx)
  exact ⟨fun h => (q h).1,fun h sub ex => ((q h).2.1 sub ex).2,fun h => (q h).2.2.1,
    fun e => (q (by omega)).2.2.2.1 e,fun e => (q (by omega)).2.2.2.2 e,
    fun h => (r h).1,fun h => (r h).2.1,fun e => (r (by omega)).2.2 e⟩

#print axioms pass.sound
end PA757.Review.Tables
