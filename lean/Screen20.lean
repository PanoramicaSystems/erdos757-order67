import FullStar
/- Bit columns cover two requests and all but one third vertex, with full fallback for exceptions.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}
variable {r' : Row} {log : Grid} {p : link} {marks : ℝ → ℕ}

theorem screen.meet (c : Chart K G n f) (m : G.length = K.card) (b : book n t G w)
    (s : t ≤ tau K) (len : n ≤ w.length)
    (e0 : e ∈ requests G n true) (r0 : r ∈ requests G n true) (p0 : r' ∈ requests G n true)
    (d : Disjoint (put f e) (put f r)) (de : Disjoint (put f e) (put f r'))
    (dr : Disjoint (put f r) (put f r')) (pp : Given K true (put f r'))
    (fresh : x ∉ verts K) (ok : InA H) (sub : K ⊆ H)
    (he : insert x (put f e) ∈ H) (hr : insert x (put f r) ∈ H) (hp : insert x (put f r') ∈ H)
    (test : screen n G w log e r) : CanMeet K {put f e, put f r, put f r'} := by
  have sm {e : Row} (h : e ∈ requests G n true) : ∀ i ∈ e, i < n :=
    fun _ h' => within (candidates_small n G) (List.mem_filter.mp h).1 h'
  simp only [screen,Bool.or_eq_true,bne_iff_ne] at test
  rcases test with (a|a)|a
  · exact (Finset.not_disjoint_iff_nonempty_inter.mpr (bits_meet a) d).elim
  · obtain ⟨p,q,ne,h⟩ := Finset.card_eq_two.mp pp.card
    have pe : p ∈ put f r' := by simp [h]
    have qe : q ∈ put f r' := by simp [h]
    obtain ⟨i,hi,rfl⟩ := c.point (pp.sub pe)
    obtain ⟨j,hj,rfl⟩ := c.point (pp.sub qe)
    have pi := (panel_iff c m hi (low:=true)).mpr (pp.select _ pe)
    have pj := (panel_iff c m hj (low:=true)).mpr (pp.select _ qe)
    have off {e : Row} {k} (d : Disjoint (put f e) (put f r')) (a : f k ∈ put f r') :
        k ∉ e := fun h => Finset.disjoint_left.mp d (put_mem.mpr ⟨_,h,rfl⟩) a
    rw [h]
    exact wide.serve c b s len a (sm e0) (sm r0) hi hj (fun h => ne (congrArg f h)) pi pj
      (off de pe) (off dr pe) (off de qe) (off dr qe)
  exact fullTest.meet c b s (sm e0) (sm r0) (sm p0) de dr fresh ok sub he hr hp
    (List.all_eq_true.mp a r' p0)

def Denied (G : Grid) := ∀ K, Residual20 K → Model G K → False

theorem checked20.deny (h : checked20 G w log) : Denied G := by
  intro K res model
  obtain ⟨⟨⟨⟨small,m⟩,len⟩,b⟩,test⟩ := show
      (((bounded 20 G ∧ G.length = 15) ∧ 20 ≤ w.length) ∧ book 20 8 G w) ∧
        checkPairs (screen 20 G w log) (requests G 20 true) by
    simpa only [checked20,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using h
  obtain ⟨f,c⟩ := model.chart small res.v.verts.ge
  obtain ⟨H,D,ms,x,ok,sub,fresh,add,q⟩ := res.unmet
  have card := m.trans res.v.edges.symm
  have s := res.v.cover.ge
  obtain ⟨u,v,p,uv,up,vp,eq⟩ := Finset.card_eq_three.mp q.count
  have hu : u ∈ D := by simp [eq]
  have hv : v ∈ D := by simp [eq]
  have hp : p ∈ D := by simp [eq]
  have pair {p : link} (hp : p ∈ D) : Given K true p := by
    refine ⟨q.pair _ hp,(edge_subset_verts hp).trans q.used.onVerts,q.free _ hp (q.pair _ hp),?_⟩
    intro x hx _
    have hh := mem_verts_of_mem hp hx
    exact q.lm _ (q.used.onVerts hh) (mark_of q.used hh)
  obtain ⟨e,e0,rfl⟩ := (pair hu).row c card
  obtain ⟨r,r0,rfl⟩ := (pair hv).row c card
  obtain ⟨r',p0,rfl⟩ := (pair hp).row c card
  have d := q.dis _ hu _ hv uv
  have de := q.dis _ hu _ hp up
  have dr := q.dis _ hv _ hp vp
  apply q.bad
  rw [eq]
  rcases checkPairs.order test e0 r0 (fun h => uv (congrArg (put f) h)) with a|a
  · exact screen.meet c card b s len e0 r0 p0 d de dr (pair hp) fresh ok sub
      (add _ hu) (add _ hv) (add _ hp) a
  rw [Finset.insert_comm]
  exact screen.meet c card b s len r0 e0 p0 d.symm dr de (pair hp) fresh ok sub
    (add _ hv) (add _ hu) (add _ hp) a

#print axioms checked20.deny
end PA757.Review.Tables
