import EightPoint
/- The three remaining triples on seven points have a central triple touching the other two separately.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

def pathGrid : Grid := [[0,1,2],[0,3,4],[1,5,6]]

theorem stem (lin : IsL3 K) (n : (verts K).card = 7) (m : K.card = 3) (t : 2 ≤ tau K) :
    ∃ f, Chart K pathGrid 7 f := by
  obtain ⟨e,f,g,ef,eg,fg,eq⟩ := Finset.card_eq_three.mp m
  have touch {a b c : link} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (bc : b ≠ c)
      (ab : Disjoint a b) : ¬ Disjoint a c := by
    intro ac
    have sub := Finset.union_subset (edge_subset_verts ha)
      (Finset.union_subset (edge_subset_verts hb) (edge_subset_verts hc))
    have card := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),n,
      lin.card3 _ ha] at card
    have := lin.linear _ hb _ hc bc
    have sum := Finset.card_union_add_card_inter b c
    rw [lin.card3 _ hb,lin.card3 _ hc] at sum
    omega
  have he : e ∈ K := by rw [eq];simp
  have hf : f ∈ K := by rw [eq];simp
  have hg : g ∈ K := by rw [eq];simp
  have center : ∃ a b c : link, K = {a,b,c} ∧ ¬ Disjoint a b ∧ ¬ Disjoint a c := by
    by_cases dis : Disjoint e f
    · exact ⟨g,e,f,by rw [eq];ext;simp only [Finset.mem_insert,Finset.mem_singleton];tauto,
        fun h => touch he hf hg fg dis h.symm,fun h => touch hf he hg eg dis.symm h.symm⟩
    by_cases sep : Disjoint e g
    · exact ⟨f,e,g,by rw [eq,Finset.insert_comm e f],fun h => dis h.symm,
        fun h => touch hg he hf ef sep.symm h.symm⟩
    exact ⟨e,f,g,eq,dis,sep⟩
  obtain ⟨a,b,c,abc,ab,ac⟩ := center
  obtain ⟨p,pa,pb⟩ := Finset.not_disjoint_iff.mp ab
  obtain ⟨q,qa,qc⟩ := Finset.not_disjoint_iff.mp ac
  have pq : p ≠ q := by
    rintro rfl
    have cov : IsTransversal K {p} := by
      intro i hi
      rw [abc] at hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      exact ⟨p,Finset.mem_inter.mpr ⟨by rcases hi with rfl|rfl|rfl <;> assumption,by simp⟩⟩
    have := tau_le_card cov
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨r,_,_,ea⟩ := exists_third lin (show a ∈ K by simp [abc]) pa qa pq
  obtain ⟨i,j,_,_,_,eb⟩ := exists_eq_triple (lin.card3 _ (show b ∈ K by simp [abc])) pb
  obtain ⟨k,l,_,_,_,ec⟩ := exists_eq_triple (lin.card3 _ (show c ∈ K by simp [abc])) qc
  refine ⟨label [p,q,r,i,j,k,l],chart ?_ (by decide) n.ge⟩
  rw [abc,ea,eb,ec]
  simp only [pathGrid,build_cons,build_nil,put_cons,put_empty]
  rfl

theorem Octet.lift (h : Octet K) : Shown (augment 7 2 pathGrid) K := by
  obtain ⟨x,hx,dx,n⟩ := h.point
  have := card_eq_card_del_add_deg K x
  have := tau_le_tau_del_add_one h.a.inA.edges_nonempty x
  have := h.v.edges
  have := h.v.cover
  obtain ⟨f,c⟩ := stem (h.a.inA.mono (del_subset K {x})).1 n (by omega) (by omega)
  exact lifts h.a.inA dx hx h.v.verts c

#print axioms Octet.lift
end PA757.Review.Tables
