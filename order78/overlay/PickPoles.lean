/- Private experimental modification. Unbounded induction trial. -/
import DirectModel
/- Reading the two positions at a leaf in an ordered component and naming the remaining marks.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {A B H K L R D : sys} {s t : Mini} {f g : ℕ → ℝ} {k l m n : ℕ}
  {u v w i j a b p q x y z : ℝ} {e r I : link} {d : ℝ → ℕ}

theorem four_distinct (sz : ({i,a,j,b}:link).card = 4) : D4 i a j b := by
  have eq : [i,a,j,b].toFinset.card = [i,a,j,b].length := by simpa using sz
  have nd : [i,a,j,b].Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=([i,a,j,b]:Multiset ℝ))).mp eq
  simp [List.nodup_cons,not_or] at nd
  unfold D4
  tauto

theorem omit_leaf (he : e ∈ D) (hx : x ∈ e) (dx : deg D x = 1) :
    del D {x} = D.erase e := by
  ext r
  rw [del,Finset.mem_filter,Finset.disjoint_singleton_right,Finset.mem_erase]
  exact ⟨fun h => ⟨fun eq => h.2 (eq.symm ▸ hx),h.1⟩,
    fun h => ⟨h.2,fun hx' => h.1 (leaf_only dx he hx h.2 hx')⟩⟩

theorem Reading.poles (c : Reading A s f) (a : InA A) (hk : k < s.n)
    (leaf : deg A (f k) = 1) (ha : ({i,j,f k}:link) ∈ A) :
    ∃ m n, (m,n) ∈ poles8or10 s k ∧ m < s.n ∧ n < s.n ∧ f m = i ∧ f n = j := by
  obtain ⟨m,hm,mi⟩ := c.c.point (mem_verts_of_mem ha (by simp : i ∈ ({i,j,f k}:link)))
  obtain ⟨n,hn,nj⟩ := c.c.point (mem_verts_of_mem ha (by simp : j ∈ ({i,j,f k}:link)))
  have mn : m ≠ n := fun eq => (triple_ne a.1 ha).1 (by rw [← mi,← nj,eq])
  rw [c.c.degree c.m hk] at leaf
  refine ⟨m,n,List.mem_filter.mpr ⟨mem_picks (List.mem_range.mpr hm) (List.mem_range.mpr hn) mn,
    (Bool.and_eq_true ..).mpr ⟨beq_iff_eq.mpr leaf,?_⟩⟩,hm,hn,mi,nj⟩
  obtain ⟨e,he,h⟩ := build_mem.mp (c.c.eq ▸ ha : _ ∈ build f s.grid)
  apply List.contains_iff_mem.mpr
  refine List.mem_map.mpr ⟨e,he,?_⟩
  apply Nat.eq_of_testBit_eq
  intro l
  apply Bool.eq_iff_iff.mpr
  rw [mask_bit,mask_bit]
  constructor
  · intro hl
    have lt := within c.c.small he hl
    have mem := (c.c.mem lt he).mpr hl
    rw [h,← mi,← nj] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact mem.imp (c.c.same lt hm) (Or.imp (c.c.same lt hn) (c.c.same lt hk))
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl)
  · exact (c.c.mem hm he).mp (by rw [h,mi];simp)
  · exact (c.c.mem hn he).mp (by rw [h,nj];simp)
  exact (c.c.mem hk he).mp (by rw [h];simp)

theorem half_bad (h : Divided R L D B I i j p q d)
    (cap : cost L (pins (insert p I)) ≤ 172) (m : R.card = 12) (hx : x ∈ I) :
    SplitBad D B q p x := by
  have he : Prior 68 := no_challenge.outer local_checked
  have y := h.kept (h.residue.sub hx)
  rw [← h.split,verts_union] at y
  rcases Finset.mem_union.mp y with z|z
  · exact .inl ⟨z,h.low_for h.hd (Finset.mem_insert_of_mem hx),
      h.no_both_d he (by omega) (by omega) hx⟩
  exact .inr ⟨z,h.low_for h.hb (Finset.mem_insert_of_mem hx),
    h.no_both_b he (by omega) (by omega) hx⟩

#print axioms Reading.poles
end PA757.Review.Tables
