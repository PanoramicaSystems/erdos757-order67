import IslandLeaves
/- Identifying two leaves. The F7 orientation follows TripleMerge.lean.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

variable {v w i j : ℝ}
open PA757.Merge

theorem reroute_pack (h : PA757.Merge.Data A u v p q i j) :
    J A ≤ J (system A u v p q i j) + 6 := by
  let e : link := {v,i,j}
  let g : link := {i,j,u}
  have he : e ∈ A := h.right
  have eq : system A u v p q i j = insert g (A.erase e) := by
    rw [← h.image]
    ext f
    rw [Finset.mem_image,Finset.mem_insert]
    constructor
    · rintro ⟨a,ha,rfl⟩
      by_cases va : v ∈ a
      · exact .inl (ite_eq_left va)
      rw [reroute,ite_eq_right va]
      exact .inr (Finset.mem_erase.mpr ⟨fun ae => va (by rw [ae];simp [e]),ha⟩)
    rintro (rfl|h')
    · exact ⟨e,he,ite_eq_left (by simp [e])⟩
    obtain ⟨ne,fa⟩ := Finset.mem_erase.mp h'
    exact ⟨f,fa,ite_eq_right (fun vf => ne (h.only_right _ fa vf))⟩
  have sub : verts A \ verts (A.erase e) ⊆ e := by
    intro x hx
    obtain ⟨xa,nx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨f,hf,xf⟩ := in_verts_iff.mp xa
    by_cases fe : f = e
    · exact fe ▸ xf
    exact (nx (mem_verts_of_mem (Finset.mem_erase.mpr ⟨fe,hf⟩) xf)).elim
  have gr : g.card ≤ 3 := Finset.card_le_three
  have := Finset.card_le_card sub
  have := h.allowed.inA.1.card3 _ he
  have := J_loss (Finset.erase_subset e A)
  have := J_insert (A.erase e) g
  rw [eq]
  omega

theorem creates_arrow (h : PA757.Merge.Data A u v p q i j) (he : Prior M) (m : A.card < M)
    (vA : val A ≤ 145) : ¬ F7Free (system A u v p q i j) := by
  intro free
  let L := system A u v p q i j
  have a : InA L := ⟨h.regular,free⟩
  have n : Noncubic L :=
    ⟨u,mem_verts_of_mem (show ({i,j,u}:link) ∈ L from Finset.mem_insert_self _ _)
      (by simp),h.deg_low.trans_lt (by decide)⟩
  have al := Allowed.of_connected a h.subcubic n h.cut.connected
  have ml : L.card ≤ A.card := ident_card h.left h.right h.disj
  have vl : (verts L).card + 1 ≤ (verts A).card :=
    ident_verts h.allowed.inA.1 h.left h.right h.disj
  have tl : tau A ≤ tau L := ident_tau h.allowed.inA.edges_nonempty h.only_left h.only_right h.incomp
  have jl : J A ≤ J L + 6 := reroute_pack h
  have h0 := he L al h.cut (ml.trans_lt m)
  rw [val_eq] at vA h0
  omega

theorem identify_arrow (h : PA757.Merge.Data H u v p q i j) (he : Prior M) (m : H.card < M)
    (vH : val H ≤ 145) : Arrow H u v ∨ Arrow H v u := by
  have hs := del_subset H {u,v}
  have hnu : u ∉ verts (del H {u,v}) :=
    Finset.disjoint_right.mp (disjoint_verts_del H {u,v}) (by simp)
  rcases gadget_cases (h.allowed.inA.mono hs).2 hnu (creates_arrow h he m vH) with ha|ha
  · obtain ⟨x,a,k,l,hx,hp,hq,hb,-⟩ := ha
    have hx' : ({v,x,a}:link) ∈ H := by
      rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.right
      exact mem_of_perm h.right (fun _ => or_congr Iff.rfl or_comm)
    exact Or.inr ⟨x,a,p,q,k,l,hx',h.left,hs hp,hs hq,hs hb⟩
  obtain ⟨x,a,k,l,hx,hi,hj,hb,-⟩ := ha
  have hx' : ({u,x,a}:link) ∈ H := by
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.left
    exact mem_of_perm h.left (fun _ => or_congr Iff.rfl or_comm)
  exact Or.inl ⟨x,a,i,j,k,l,hx',h.right,hs hi,hs hj,hs hb⟩

theorem Island.arrow (r : Island H A M u v w) (many : A.card ≠ 1)
    (du : deg A u = 1) (dv : deg A v = 1) : Arrow A u v ∨ Arrow A v u := by
  obtain ⟨p,q,hp,_⟩ := leaf_triple r.a.inA du
  obtain ⟨i,j,hi,_⟩ := leaf_triple r.a.inA dv
  have dis := r.separated many du dv _ hp (by simp) _ hi (by simp)
  exact identify_arrow (p:=p) (q:=q) (i:=i) (j:=j)
    ⟨r.a,r.c,du,dv,hp,hi,dis,r.uv⟩ r.base.prior r.side.lt r.cheap

#print axioms Island.arrow
end PA757.Review.Psi
