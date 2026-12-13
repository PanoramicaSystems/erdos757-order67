import SmallRows
/- The degree-four split at 17 has exactly two single edges and a tight ten. All ten-side contacts lie on its leaf triple.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem ten_with_leaf (a : Admissible H) (c : Connected H) (h : slack H = 0)
    (n : (verts H).card = 10) (l : ∃ x, deg H x = 1) :
    ∃ G ∈ highAtoms, ∃ f, Label H G f := by
  have cf := cut_free a.ha a.hs (by omega) c
  have v := (ten_cplus a c h n).1
  by_cases sub : Subcubic H
  · have al := Allowed.of_connected a.ha sub (noncubic_of_sparse a.ha a.hs c.1) c
    obtain ⟨G,hg,u⟩ := labels al cf ⟨v,l⟩
    exact ⟨_,List.mem_cons_of_mem _ hg,u⟩
  obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) sub
  have hg : ten4 ∈ highAtoms := List.mem_cons_self ..
  exact ⟨_,hg,labelled v (ten_four a h cf v dx) hg⟩

theorem split17 (h : Raised H F D x) (eq : touched F D = comps F)
    (b : slack H = 0) (n : (verts H).card = 17) :
    ∃ A B C : sys, comps F = {A,B,C} ∧ (verts A).card = 10 ∧ B.card = 1 ∧ C.card = 1 ∧
      A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have hf := h.order
  have hm := h.count
  have cap := h.s.size_le
  have nz := h.s.touched_ne.card_pos
  rw [eq] at cap nz
  have each : ∀ A ∈ comps F, ((verts A).card = 3 ∧ A.card = 1) ∨
      ((verts A).card = 10 ∧ A.card = 7) := by
    intro A ha
    have sub := (isClosedIn_of_mem_comps ha).1
    have := Finset.card_le_card (verts_mono sub)
    have ll := little_tight (h.s.adm.sub sub) (connected_component h.s.adm.ha ha)
      (component_tight h.s.adm (h.b.trans b) ha) (by omega)
    have := Finset.card_le_card sub
    have := sparse_count h.adm.ha h.adm.hs (show H.Nonempty from (nonempty_of_mem_comps ha).mono (sub.trans h.sub))
    unfold little at ll
    omega
  have hn := sum_card_verts_comps h.s.adm.ha.edges_nonempty
  have he := sum_card_comps h.s.adm.ha.edges_nonempty
  by_cases three : (comps F).card = 3
  · obtain ⟨X,Y,Z,xy,xz,yz,ec⟩ := Finset.card_eq_three.mp three
    rw [ec,sum_tri _ xy xz yz] at hn he
    have := each X (by rw [ec];simp)
    have := each Y (by rw [ec];simp)
    have := each Z (by rw [ec];simp)
    by_cases u : (verts X).card = 10
    · exact ⟨X,Y,Z,ec,u,by omega,by omega,xy,xz,yz⟩
    by_cases v : (verts Y).card = 10
    · exact ⟨Y,X,Z,ec.trans (Finset.insert_comm ..),v,by omega,by omega,xy.symm,yz,xz⟩
    exact ⟨Z,X,Y,by rw [ec];ext;simp;tauto,by omega,by omega,by omega,xz.symm,yz.symm,xy⟩
  by_cases two : (comps F).card = 2
  · obtain ⟨X,Y,xy,ec⟩ := Finset.card_eq_two.mp two
    rw [ec,Finset.sum_pair xy] at hn he
    have := each X (by rw [ec];simp)
    have := each Y (by rw [ec];simp)
    omega
  obtain ⟨X,ec⟩ := Finset.card_eq_one.mp (show (comps F).card = 1 by omega)
  rw [ec,Finset.sum_singleton] at hn he
  have := each X (by rw [ec];simp)
  omega

theorem contacts17 (hd : Demands F D) (b : slack F = 0)
    (h3 : (touched F D).card = 3) (ha : A ∈ touched F D) (n : (verts A).card = 10) :
    ∃ G ∈ highAtoms, ∃ f, Label A G f ∧ verts A ∩ verts D ⊆ ({f 0,f 1,f 2}:link) := by
  have a := hd.adm.sub (port_sub ha)
  have c := connected_component hd.adm.ha (touch_sub ha)
  have ba := component_tight hd.adm b (touch_sub ha)
  obtain ⟨p,hp,q,hq,ip⟩ := hd.three_incompatible h3 ha
  have l := (tight_inc a c ba hp hq ip).2
  obtain ⟨G,hg,f,y⟩ := ten_with_leaf a c ba n (l.elim (fun dx => ⟨_,dx⟩) (fun dx => ⟨_,dx⟩))
  have ht : Tools F D := fun _ hC =>
    tool_tight (hd.adm.sub (port_sub hC)) (connected_component hd.adm.ha (touch_sub hC))
      (component_tight hd.adm b (touch_sub hC))
  refine ⟨G,hg,f,y,?_⟩
  intro z hz
  obtain ⟨za,zd⟩ := Finset.mem_inter.mp hz
  obtain ⟨e,he,ze⟩ := in_verts_iff.mp zd
  obtain ⟨r,hr,ar,re⟩ := hd.second ha e
  obtain ⟨w,wr,wa⟩ := met_point ar
  have bad : Incomp A z w := fun _ h v => hd.three_bad ht h3 ha
    (seen_iff.mpr ⟨he,meeting_of_mem (touch_sub ha) ze za⟩) (seen_iff.mpr ⟨hr,ar⟩) re.symm
    (pair_meet ze wr (fun g => g _ h v))
  obtain ⟨adj,leaf⟩ := tight_inc a c ba za wa bad
  obtain ⟨zw,r,hr,rz,rw⟩ := adj_iff_incident.mp adj
  obtain ⟨i,j,h,rfl,_⟩ := y.arm ⟨zw,⟨_,hr,rz,rw⟩,leaf⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [arms] at h;omega
  rcases this with rfl|rfl|rfl <;> simp

#print axioms split17
#print axioms contacts17
end PA757.Review.Tables
