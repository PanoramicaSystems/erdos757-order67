import TwoCold
/- Joining all contact marks by a fresh triple and paying for the new leaf.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem attach_free (s : Sufficient H b) (all : ∀ x, 0 < b x → x ∈ e) :
    CutFree (insert e H) := by
  have limit : ∀ A B : sys, A.Nonempty → Disjoint A B → A ∪ B = insert e H → e ∈ B →
      2 ≤ (verts A ∩ verts B).card := by
    intro A B ha dis eq he
    have sub : A ⊆ H := by
      intro f hf
      have hn : f ≠ e := fun hh => Finset.disjoint_left.mp dis hf (hh.symm ▸ he)
      have hi : f ∈ insert e H := eq ▸ Finset.mem_union_left _ hf
      exact (Finset.mem_insert.mp hi).resolve_left hn
    have off : H \ A ⊆ B := by
      intro f hf
      obtain ⟨fh,fa⟩ := Finset.mem_sdiff.mp hf
      have hi : f ∈ A ∪ B := eq.symm ▸ Finset.mem_insert_of_mem fh
      exact (Finset.mem_union.mp hi).resolve_left fa
    refine (s.2 A sub ha).trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hx,bx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨hx,bx.elim (fun h => mem_verts_of_mem he (all _ h)) (fun h => verts_mono off h)⟩
  refine ⟨Finset.insert_nonempty _ _,?_⟩
  intro A B ha hb dis eq
  have hi : e ∈ A ∪ B := eq.symm ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_union.mp hi with he|he
  · rw [Finset.inter_comm]
    exact limit B A hb dis.symm ((Finset.union_comm _ _).trans eq) he
  exact limit A B ha dis eq he

theorem J_attach (hw : z ∉ verts H) (ne : x ≠ y) : J H ≤ J (insert {x,y,z} H) + 1 := by
  let K : sys := insert {x,y,z} H
  have ports : Ports H K {x,y} := by
    refine ⟨Finset.subset_insert _ _,?_⟩
    intro e he no a ha av
    rw [(Finset.mem_insert.mp he).resolve_right no] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    exact ha.imp_right (fun h => h.resolve_right (fun eq => hw (eq ▸ av)))
  obtain ⟨T,ht,eq⟩ := best H
  obtain ⟨X,hs,inside,hc⟩ := ht.spare ports
  rw [Finset.card_pair ne] at hc
  have h' : Pack K (insert z X) := by
    apply hs.insert (Eligible.leaf (deg_fresh_leaf hw (by simp)))
    intro w hw' a u v
    obtain ⟨wt,sp⟩ := inside w hw'
    have hh := ports.revert sp (Share.self (ht.sub wt)) v
    obtain ⟨e,he,ze,ae⟩ := u
    exact sp a (ports.2 _ he (fresh_notMem hw ze) _ ae hh.symm.mem) hh
  have nz : z ∉ X := fun h => hw (ht.sub (inside _ h).1)
  have hh := h'.le
  rw [Finset.card_insert_of_notMem nz] at hh
  change _ ≤ J K + 1
  omega

structure Attach (H T : sys) (x y z : ℝ) : Prop where
  eq : T = insert {x,y,z} H
  a : Allowed T
  c : CutFree T
  fresh : z ∉ verts H
  leaf : deg T z = 1
  n : (verts T).card = (verts H).card + 1
  m : T.card = H.card + 1
  t : tau T = tau H + 1
  bill : val T ≤ cost H (pins {x,y}) - 358

theorem Polar.grow (h : Polar H A B x y M) (fz : z ∉ verts B) :
    Attach B (insert {x,y,z} B) x y z := by
  have r := h.edge.rev
  have ne := h.ne
  have hx : x ∈ ({x,y}:link) := by simp
  have hy : y ∈ ({x,y}:link) := by simp
  have a := r.a.add_fresh (r.vertices hx) (r.vertices hy) fz ne (by
    intro u
    obtain ⟨_,e,he,xe,ye⟩ := adj_iff_incident.mp u
    exact h.nonadj ⟨e,he,xe,ye⟩) (r.low hx) (r.low hy)
  have c : CutFree (insert {x,y,z} B) := attach_free r.s (by
    intro w hw
    simp only [pins_pos,Finset.mem_insert,Finset.mem_singleton] at hw ⊢
    tauto)
  have n := congrArg Finset.card (add_leaf_verts (r.vertices hx) (r.vertices hy) z)
  rw [Finset.card_insert_of_notMem fz] at n
  have m := Finset.card_insert_of_notMem (fresh_notMem fz (show z ∈ ({x,y,z}:link) by simp))
  have t : tau (insert {x,y,z} B) = tau B + 1 := by
    apply le_antisymm _ (tau_insert_fresh_ge r.a.inA.edges_nonempty fz
      (fun T ht hv => h.coldx ⟨T,ht,hv⟩) (fun T ht hv => h.coldy ⟨T,ht,hv⟩))
    obtain ⟨T,ht,_⟩ := exists_tauSet r.a.inA.edges_nonempty
    have tr : IsTransversal (insert {x,y,z} B) (insert z T) := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact ⟨z,by simp⟩
      exact isTransversal_mono (Finset.subset_insert _ _) ht.1 _ he
    exact (tau_le_card tr).trans ((Finset.card_insert_le _ _).trans (by rw [ht.2]))
  refine ⟨rfl,a,c,fz,deg_fresh_leaf fz (by simp),n,m,t,?_⟩
  have := J_attach fz ne
  rw [cost_eq,r.w,Finset.card_pair ne,val_eq,val_eq,n,m,t]
  omega

#print axioms Polar.grow
end PA757.Review.Psi
