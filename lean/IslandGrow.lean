import Island
/- Removing a degree-two contact and adjoining a pair with a fresh leaf.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w l : ℝ}

theorem Island.connect (r : Island H A M u v w) (du : deg A u = 2) (y : ℝ) :
    Connected (insert {v,w,y} (del A {u})) := by
  let e : link := {v,w,y}
  let T := insert e (del A {u})
  have no : ∀ C R : sys, C.Nonempty → C ∪ R = T →
      Disjoint (verts C) (verts R) → e ∈ R → False := by
    intro C R nc eq dis er
    have sub : C ⊆ del A {u} := by
      intro g hg
      have gt : g ∈ T := eq ▸ Finset.mem_union_left _ hg
      apply (Finset.mem_insert.mp gt).resolve_left
      intro ge
      exact Finset.disjoint_left.mp dis
        (mem_verts_of_mem hg (show v ∈ g by rw [ge];simp [e])) (mem_verts_of_mem er (by simp [e]))
    have ca := sub.trans (del_subset A {u})
    have off : Disjoint (verts C) (verts (H \ A)) := by
      apply Finset.disjoint_left.mpr
      intro z zc zb
      have hh : z ∈ border H A := Finset.mem_inter.mpr ⟨verts_mono ca zc,zb⟩
      rw [r.edge] at hh
      rcases Finset.mem_insert.mp hh with h|h
      · exact Finset.disjoint_left.mp (disjoint_verts_del A {u}) (verts_mono sub zc)
          (Finset.mem_singleton.mpr h)
      exact Finset.disjoint_left.mp dis zc (mem_verts_of_mem er (show z ∈ e by
        simp only [e,Finset.mem_insert,Finset.mem_singleton] at h ⊢;tauto))
    have n := r.base.exterior3 (ca.trans r.sub.1) Finset.sdiff_subset nc
      (Finset.sdiff_nonempty.mpr r.sub.2) off
    have le : exterior H C ⊆ A \ del A {u} := by
      intro g hg
      obtain ⟨hgs,z,hz⟩ := Finset.mem_filter.mp hg
      obtain ⟨gh,gc⟩ := Finset.mem_sdiff.mp hgs
      obtain ⟨zg,zc⟩ := Finset.mem_inter.mp hz
      refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
      · by_contra ga
        exact Finset.disjoint_left.mp off zc (mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨gh,ga⟩) zg)
      intro gt
      have gr : g ∈ C ∪ R := by rw [eq];exact Finset.mem_insert_of_mem gt
      exact Finset.disjoint_left.mp dis zc (mem_verts_of_mem ((Finset.mem_union.mp gr).resolve_left gc) zg)
    have h := n.trans (Finset.card_le_card le)
    rw [single_loss_eq,du] at h
    omega
  refine ⟨Finset.insert_nonempty _ _,?_⟩
  intro C R nc nr _ eq
  have te : e ∈ C ∪ R := eq.symm ▸ Finset.mem_insert_self _ _
  by_contra! bad
  have dis : Disjoint (verts C) (verts R) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  exact (Finset.mem_union.mp te).elim
    (no R C nr ((Finset.union_comm _ _).trans eq) dis.symm) (no C R nc eq dis)

theorem Island.grown (r : Island H A M u v w) (du : deg A u = 2)
    (g : GrowResult A u v w y l) :
    let L := twoEdge A u v w y l
    deg L u = 3 ∧ Connected (del L {u,l}) ∧ deg (del L {u,l}) y = 1 := by
  have yu : y ≠ u := fun h => g.fresh (h.symm ▸ r.hu)
  have la : l ∉ verts A := fun h => g.fresh' (Finset.mem_insert_of_mem h)
  have yl : y ≠ l := fun h => g.fresh' (Finset.mem_insert.mpr (.inl h.symm))
  have lv : l ≠ v := fun h => la (h.symm ▸ r.hv)
  have lw : l ≠ w := fun h => la (h.symm ▸ r.hw)
  have no : l ∉ ({v,w,y}:link) := by simp [lv,lw,yl.symm]
  have n : l ∉ verts (insert {v,w,y} A) := by rw [verts_insert];simp [lv,lw,yl.symm,la]
  have mis : u ∉ ({v,w,y}:link) := by simp [r.ne.1,r.ne.2.1,yu.symm]
  dsimp only
  constructor
  · rw [twoEdge,deg_insert_fresh (fresh_notMem n (by simp : l ∈ ({y,u,l}:link))),
      deg_insert_fresh (fresh_notMem g.fresh (by simp : y ∈ ({v,w,y}:link)))]
    simp [mis,du]
  have eq : del (twoEdge A u v w y l) {u,l} = insert {v,w,y} (del A {u}) := by
    ext e
    simp only [twoEdge,del,Finset.mem_filter,Finset.mem_insert,Finset.disjoint_insert_right,
      Finset.disjoint_singleton_right]
    constructor
    · rintro ⟨(rfl|rfl|h),a,b⟩
      · exact (a (by simp)).elim
      · exact .inl rfl
      exact .inr ⟨h,a⟩
    rintro (rfl|⟨h,nh⟩)
    · exact ⟨.inr (.inl rfl),mis,no⟩
    exact ⟨.inr (.inr h),nh,fun e' => la (mem_verts_of_mem h e')⟩
  rw [eq]
  exact ⟨r.connect du y,deg_fresh_leaf (fun h => g.fresh (verts_mono (del_subset A {u}) h)) (by simp)⟩

#print axioms Island.grown
end PA757.Review.Psi
