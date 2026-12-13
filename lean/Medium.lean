import MidLeaf
/- Closing the medium range and excluding complete cross incompatibility.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem LeafDrop.mid (h : LeafDrop H R I p q) (he : Prior M) (i : LocalInput)
    (m : H.card ≤ M) (v : val H ≤ 102) (ne : p ≠ q) : MidRow H := by
  obtain ⟨e,he',pe,qe⟩ := h.hit
  obtain ⟨t,_,_,eq⟩ := exists_third h.a.inA.1 he' pe qe ne
  obtain ⟨z,L,g⟩ := h.toColdSet.replace h.left h.right (eq ▸ he')
  have hm := h.size
  have ct := h.count
  have bill := h.price
  obtain ⟨A,B,d,ca,cb,ya,yb,va,vb,s⟩ := g.sides (he.light i.atom M) he
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have side : Sides L A B := ⟨g.allowed.inA,d.pair,d.distinct⟩
  have h1 := side.m
  have h2 := g.card
  have hn := side.n
  rw [g.verts_eq,Finset.card_insert_of_notMem g.fresh] at hn
  have := h.verts_eq
  have := d.tau_joint
  have := h.drop
  have ra := he.table i (g.allowed.component d.hd) ca (by omega) (by omega) (.inr ya)
  have rb := he.table i (g.allowed.component d.hb) cb (by omega) (by omega) (.inr yb)
  rcases ra.two (by omega) with a|a <;> rcases rb.two (by omega) with b|b <;>
    have := a.min <;> have := b.min <;> obtain ⟨na,ma,ta⟩ := a.1 <;> obtain ⟨nb,mb,tb⟩ := b.1
  · exact .inr (.inl ⟨⟨by omega,by omega,by omega⟩,by omega⟩)
  · exact .inr (.inr ⟨⟨by omega,by omega,by omega⟩,by omega⟩)
  · exact .inr (.inr ⟨⟨by omega,by omega,by omega⟩,by omega⟩)
  omega

theorem deg_le_one_single (one : H.card = 1) (x : ℝ) : deg H x ≤ 1 :=
  (Finset.card_filter_le H (x ∈ ·)).trans one.le

theorem leaf_corners (a : InA H) (c : CutFree H) (he : e ∈ H)
    (hx : x ∈ e) (hy : y ∈ e) (ne : x ≠ y) (dx : deg H x = 1) (many : H.card ≠ 1) :
    2 ≤ deg H y := by
  have := one_le_deg (mem_verts_of_mem he hy)
  by_contra! hi
  apply many
  rw [c.double_leaf a he hx hy ne dx (by omega),Finset.card_singleton]

theorem Regular.two_partners (h : Regular H M) (he : Prior M) (i : LocalInput)
    (hx : x ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dx : deg H x ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (pq : p ≠ q) (ip : Incomp H x p) (iq : Incomp H x q) :
    deg H x = 1 ∧ ({x,p,q}:link) ∈ H := by
  have a := h.a
  have d : deg H x = 1 := by
    have := one_le_deg hx
    by_contra no
    exact pq (h.one_partner he i (by omega) hp hq dp dq ip iq)
  obtain ⟨y,z,e,xy,xz,_⟩ := leaf_triple a.inA d
  have av := h.avail he _ hx
  have xp := av.ne_of_incomp ip
  have xq := av.ne_of_incomp iq
  let g : link := {x,y,z}
  have xe : x ∈ g := by simp [g]
  have ye : y ∈ g := by simp [g]
  have ze : z ∈ g := by simp [g]
  have done : p ∈ g → q ∈ g → ({x,p,q}:link) ∈ H := by
    intro pg qg
    rw [tri_eq_of_subset (a.inA.1.card3 _ e) xe pg qg xp xq pq]
    exact e
  refine ⟨d,?_⟩
  by_cases many : H.card = 1
  · have eq := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr e)
      (by rw [many,Finset.card_singleton])
    rw [← eq,verts_singleton] at hp hq
    exact done hp hq
  have dy := leaf_corners a.inA h.c e xe ye xy d many
  have dz := leaf_corners a.inA h.c e xe ze xz d many
  have low : ∀ t ∈ g, deg H t = 2 → ({x,p,q}:link) ∈ H := by
    intro t ht dt
    apply done
    · by_contra no
      exact h.leaf_ok he i e xe ht d dt hp dp no ip
    by_contra no
    exact h.leaf_ok he i e xe ht d dt hq dq no iq
  by_cases ly : deg H y = 2
  · exact low y ye ly
  by_cases lz : deg H z = 2
  · exact low z ze lz
  have := a.subcubic y
  have := a.subcubic z
  have := h.m
  have r := h.leaf_drop he i e d (by omega) (by omega) hp hq dp dq pq ip iq
  exact (h.clean (r.mid he i (by omega) h.v pq)).elim

theorem Regular.cross_pair (h : Regular H M) (he : Prior M) (i : LocalInput)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hp : p ∈ verts H) (hq : q ∈ verts H)
    (dx : deg H x ≤ 2) (dy : deg H y ≤ 2) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (xy : x ≠ y) (pq : p ≠ q) :
    ¬ Incomp H x p ∨ ¬ Incomp H x q ∨ ¬ Incomp H y p ∨ ¬ Incomp H y q := by
  by_contra! bad
  obtain ⟨a,b,c,d⟩ := bad
  have e := (h.two_partners he i hx hp hq dx dp dq pq a b).2
  have f := (h.two_partners he i hy hp hq dy dp dq pq c d).2
  have ne : ({x,p,q}:link) ≠ {y,p,q} := by
    intro eq
    have xp := (h.avail he _ hx).ne_of_incomp a
    have xq := (h.avail he _ hx).ne_of_incomp b
    have : x ∈ ({y,p,q}:link) := by rw [← eq];simp
    simp [xy,xp,xq] at this
  exact pq (Finset.card_le_one.mp (h.a.inA.1.linear _ e _ f ne) p (by simp) q (by simp))

#print axioms Regular.two_partners
#print axioms Regular.cross_pair
end PA757.Review.Psi
