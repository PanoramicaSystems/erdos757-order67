import MidCorner
/- Four unavailable marks from a leaf with two cubic corners.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure LeafDrop (H R : sys) (I : link) (p q : ℝ) : Prop extends ColdSet R (pins I) I where
  count : I.card = 4
  left : p ∈ I
  right : q ∈ I
  hit : Share R p q
  size : H.card = R.card + 1
  verts_eq : (verts H).card = (verts R).card + 1
  drop : tau H = tau R + 1
  price : cost R (pins I) ≤ val H + 452

theorem Regular.leaf_drop (h : Regular H M) (he : Prior M) (i : LocalInput)
    (edge : ({x,y,z}:link) ∈ H) (dx : deg H x = 1) (dy : deg H y = 3) (dz : deg H z = 3)
    (hp : p ∈ verts H) (hq : q ∈ verts H) (dp : deg H p ≤ 2) (dq : deg H q ≤ 2)
    (pq : p ≠ q) (ip : Incomp H x p) (iq : Incomp H x q) :
    LeafDrop H (del H {x}) {y,z,p,q} p q := by
  let R := del H {x}
  let I : link := {y,z,p,q}
  let e : link := {x,y,z}
  have a := h.a
  have m := h.m
  have v : cost H 0 + 90 ≤ 102 := h.v
  have xe : x ∈ e := by simp [e]
  have ye : y ∈ e := by simp [e]
  have ze : z ∈ e := by simp [e]
  have hx := mem_verts_of_mem edge xe
  obtain ⟨xy,xz,yz⟩ := triple_ne a.inA.1 edge
  have av := h.avail he _ hx
  have xp := av.ne_of_incomp ip
  have xq := av.ne_of_incomp iq
  have yp : y ≠ p := by intro h;rw [h] at dy;omega
  have yq : y ≠ q := by intro h;rw [h] at dy;omega
  have zp : z ≠ p := by intro h;rw [h] at dz;omega
  have zq : z ≠ q := by intro h;rw [h] at dz;omega
  have card : I.card = 4 := by
    rw [show I = _ from rfl,Finset.card_insert_of_notMem (show y ∉ ({z,p,q}:link) by simp [yz,yp,yq]),
      Finset.card_insert_of_notMem (show z ∉ ({p,q}:link) by simp [zp,zq]),Finset.card_pair pq]
  have sp : R ⊂ H := del_strict hx
  have ar := a.mono sp.1
  have sr := h.c.remark sp
  have size := card_eq_card_del_add_deg H x
  rw [dx] at size
  have yr : deg R y = 2 := by
    have := Cross.incident_deg a.inA edge xe ye xy
    unfold R
    omega
  have zr : deg R z = 2 := by
    have := Cross.incident_deg a.inA edge xe ze xz
    unfold R
    omega
  have vy : y ∈ verts R := mem_verts_of_deg_pos (by omega)
  have vz : z ∈ verts R := mem_verts_of_deg_pos (by omega)
  have eq : H \ R = {e} := by
    have eq : (H \ R).card = 1 := (single_loss_eq H x).trans dx
    exact (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Cross.mem_removed edge xe)) (by rw [eq,Finset.card_singleton])).symm
  have trans : ∀ t ∈ verts H, x ≠ t → t ∈ verts R := by
    intro t ht ne
    by_contra no
    obtain ⟨f,hf,tf⟩ := in_verts_iff.mp ht
    have hfr : f ∉ R := fun v => no (mem_verts_of_mem v tf)
    have hf' : f = e := Finset.mem_singleton.mp (eq ▸ Finset.mem_sdiff.mpr ⟨hf,hfr⟩)
    rw [hf'] at tf
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at tf
    rcases tf with rfl|rfl|rfl <;> contradiction
  have iso : (isolates H {x}).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hh,nt⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hv,nv⟩ := Finset.mem_sdiff.mp hh
    exact nv (trans _ hv (by intro eq;exact nt (by simp [eq])))
  have hw := weight_del_exact a.inA hx 0 iso
  rw [wz,Pi.zero_apply,dx] at hw
  have cn : Connected R := by
    have := sr.two_le_weight
    have := one_le_ncomp ar.inA.edges_nonempty
      (by obtain ⟨e,h,_⟩ := in_verts_iff.mp vy;exact ⟨e,h⟩)
    change weight R (remark H R 0) + 0 = 0 + 2*1 at hw
    exact connected_of_ncomp ar.inA (by omega)
  have sb : I ⊆ verts R := Finset.insert_subset_iff.mpr ⟨vy,Finset.insert_subset_iff.mpr
    ⟨vz,pair_subset (trans _ hp xp) (trans _ hq xq)⟩⟩
  have pinsOk : Sufficient R (pins I) := by
    rw [← Finset.inter_eq_right.mpr sb]
    apply remark_pins sr
    intro t ht bt
    rw [remark_apply ht,Pi.zero_apply,Nat.zero_add,eq] at bt
    have hte := mem_verts_of_deg_pos bt
    rw [verts_singleton] at hte
    have nx : t ≠ x := fun hx => Finset.disjoint_left.mp (disjoint_verts_del _ _) ht (by simp [hx])
    simp only [e,Finset.mem_insert,Finset.mem_singleton] at hte
    simp only [I,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have pw : weight R (pins I) = 4 := by rw [pins_card,Finset.inter_eq_right.mpr sb,card]
  have lo : ∀ t ∈ I, deg R t ≤ 2 := by
    intro t ht
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact yr.le
    · exact zr.le
    · exact (deg_mono sp.1 _).trans dp
    exact (deg_mono sp.1 _).trans dq
  have bad : ∀ t ∈ I, ¬ Available R t := by
    intro t ht
    apply av.forces_absence a.inA
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact leaf_incomp dx edge xe ye xy
    · exact leaf_incomp dx edge xe ze xz
    · exact ip
    exact iq
  have hit : Share R p q := by
    obtain ⟨f,hf,pf,qf⟩ := h.adjacent he i hx hp hq (by omega) dp dq pq ip iq
    have old : f ∈ R := by
      by_contra no
      have hh : f = e := Finset.mem_singleton.mp (eq ▸ Finset.mem_sdiff.mpr ⟨hf,no⟩)
      rw [hh] at pf
      simp [e,Ne.symm xp,Ne.symm yp,Ne.symm zp] at pf
    exact ⟨f,old,pf,qf⟩
  have vertices := card_verts_eq_del (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.card_singleton,iso,add_zero] at vertices
  have c1 := cost_one a.inA hx 0
  simp only [Pi.zero_apply,Nat.cast_zero] at c1
  have t1 := (tau_del_bounds a.inA {x}).2
  rw [Finset.card_singleton] at t1
  have := deleted he a h.c (by omega) (Finset.singleton_subset_iff.mpr hx) (by simp)
  refine ⟨⟨ar,cn,pinsOk,pw,sb,fun _ v => pins_pos.mp v,lo,bad⟩,card,by simp,by simp,hit,
    size,by omega,by omega,?_⟩
  rw [cost_eq,pw]
  rw [cost_eq _ (remark H _ 0)] at c1
  unfold val at *
  omega

#print axioms Regular.leaf_drop
end PA757.Review.Psi
