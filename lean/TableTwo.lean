import TableThree
/- A triangle test for the one-pair, two-of-three request.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def accepts (w e : Row) (i j : ℕ) := (entry w i &&& entry w j &&& hitCols w e) != 0

theorem accepts.sound (c : Chart H G n f) (b : book n t G w) (s : t ≤ tau H)
    (hi : i < n) (hj : j < n) (sm : ∀ k ∈ e, k < n) (h : accepts w e i j) :
    CanMeet H {put f e,{f i},{f j}} := by
  obtain ⟨k,h⟩ := bit_nonempty (bne_iff_ne.mp h)
  simp only [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨⟨a,d⟩,q⟩ := h
  refine ⟨_,book.from_hit b c s hi a,?_⟩
  intro u hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact selected_hit _ sm q
  · exact ⟨f i,Finset.mem_inter.mpr ⟨by simp,selected_put f hi a⟩⟩
  exact ⟨f j,Finset.mem_inter.mpr ⟨by simp,selected_put f hj d⟩⟩

def positions (n focus : ℕ) (e : Row) :=
  (List.range n).filter fun i => i != focus && !e.contains i

def triAt (n focus : ℕ) (w e : Row) :=
  e.contains focus || (positions n focus e).all fun i =>
    let bad := (positions n focus e).filter fun j => i != j && !accepts w e i j
    bad.all fun j => bad.all fun k => j == k || accepts w e j k

def noTri (n focus : ℕ) (G : Grid) (w : Row) :=
  (requests G n false).all (triAt n focus w)

def pair32 (n : ℕ) (G : Grid) (w : Row) :=
  (n != 17 || noTri n n G w) &&
   ((List.range n).all fun focus => occ G focus != 1 || noTri n focus G w)

theorem triAt.accepts_two {z : ℕ} (h : triAt n z w e) (away : z ∉ e)
    (i0 : i ∈ positions n z e) (j0 : j ∈ positions n z e) (k0 : k ∈ positions n z e)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    accepts w e i j ∨ accepts w e i k ∨ accepts w e j k := by
  have hi := List.all_eq_true.mp ((Bool.or_eq_true ..).mp h |>.resolve_left
    (fun m => away (List.contains_iff_mem.mp m))) _ i0
  by_cases a : accepts w e i j
  · exact .inl a
  by_cases b : accepts w e i k
  · exact .inr (.inl b)
  have hj := List.all_eq_true.mp hi j (List.mem_filter.mpr ⟨j0,by simp [ij,a]⟩)
  have hk := List.all_eq_true.mp hj k (List.mem_filter.mpr ⟨k0,by simp [ik,b]⟩)
  exact .inr (.inr (((Bool.or_eq_true ..).mp hk).resolve_left (fun eq => jk (beq_iff_eq.mp eq))))

theorem pair32.sound (c : Chart H G n f) (m : G.length = H.card) (nv : n = (verts H).card)
    (b : book n t G w) (s : t ≤ tau H) (h : pair32 n G w) : P32 H := by
  intro u x y z sz sub free hx hy hz xy xz yz xu yu zu arg
  have q : Given H false u := ⟨sz,sub,free,fun _ _ h => by contradiction⟩
  obtain ⟨e,he,rfl⟩ := q.row c m
  obtain ⟨i,hi,rfl⟩ := c.point hx
  obtain ⟨j,hj,rfl⟩ := c.point hy
  obtain ⟨k,hk,rfl⟩ := c.point hz
  have ij : i ≠ j := fun e => xy (congrArg f e)
  have ik : i ≠ k := fun e => xz (congrArg f e)
  have jk : j ≠ k := fun e => yz (congrArg f e)
  have sm : ∀ a ∈ e, a < n :=
    fun _ ha => within (candidates_small n G) (List.mem_filter.mp he).1 ha
  have off {i} (no : f i ∉ put f e) : i ∉ e := fun h => no (put_mem.mpr ⟨_,h,rfl⟩)
  obtain ⟨all,leaf⟩ := (Bool.and_eq_true ..).mp h
  obtain ⟨v,p,vn,iv,jv,kv⟩ : ∃ v, noTri n v G w ∧ v ∉ e ∧ i ≠ v ∧ j ≠ v ∧ k ≠ v := by
    rcases arg with eq|⟨x,dx,xe,xi,xj,xk⟩
    · exact ⟨n,((Bool.or_eq_true ..).mp all).resolve_left
        (fun ne => bne_iff_ne.mp ne (nv.trans eq)),fun hn => (sm n hn).false,hi.ne,hj.ne,hk.ne⟩
    obtain ⟨v,hv,rfl⟩ := c.point (mem_verts_of_deg_pos (by rw [dx];decide))
    have t := List.all_eq_true.mp leaf _ (List.mem_range.mpr hv)
    exact ⟨v,((Bool.or_eq_true ..).mp t).resolve_left
      (fun ne => bne_iff_ne.mp ne ((c.degree m hv).symm.trans dx)),off xe,
      fun e => xi (congrArg f e.symm),fun e => xj (congrArg f e.symm),fun e => xk (congrArg f e.symm)⟩
  have test := List.all_eq_true.mp p _ he
  have inside {i : ℕ} (hi : i < n) (ne : i ≠ v) (miss : i ∉ e) : i ∈ positions n v e := by
    simp [positions,hi,ne,miss]
  exact (triAt.accepts_two test vn (inside hi iv (off xu)) (inside hj jv (off yu))
    (inside hk kv (off zu)) ij ik jk).imp (accepts.sound c b s hi hj sm)
      (Or.imp (accepts.sound c b s hi hk sm) (accepts.sound c b s hj hk sm))

#print axioms pair32.sound
end PA757.Review.Tables
