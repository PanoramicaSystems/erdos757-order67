import Aim
/- Either the next deletion is connected or all three pairs cross.
   The cut in the original system is essential in the first alternative.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H C : sys} {d : ℝ → ℕ} {e f g I : link} {x y z a : ℝ}

def Across (T D : sys) := ∃ A B : sys, comps T = {A,B} ∧ A ≠ B ∧
    ∀ P ∈ D, A ∈ meetingPieces T P ∧ B ∈ meetingPieces T P

theorem Shed.old_mark (s : Shed K R e I d) (hf : f ∈ K \ R) (ha : a ∈ f)
    (hv : a ∈ verts R) : a ∈ I := by
  apply s.pos
  rw [s.marked,remark_apply hv,Pi.zero_apply,zero_add]
  exact one_le_deg (mem_verts_of_mem hf ha)

theorem Shed.connected_if (s : Shed K R e I d) (dx : deg R x = 2)
    (hc : C ∈ comps (del R {x})) (hi : I.erase x ⊆ verts C)
    (hf : f ∈ R \ del R {x}) (hin : f ∩ verts (del R {x}) ⊆ verts C) :
    Connected (del R {x}) := by
  let T := del R {x}
  have cl : IsClosedIn T C := isClosedIn_of_mem_comps hc
  rcases (T \ C).eq_empty_or_nonempty with hh|hh
  · have eq := Finset.Subset.antisymm cl.1 (Finset.sdiff_eq_empty_iff_subset.mp hh)
    change Connected T
    rw [← eq]
    exact connected_component (s.a.inA.mono (del_subset R {x})) hc
  have hs : (R \ T).card = 2 := (single_loss_eq R x).trans dx
  obtain ⟨g,hg,gn,eq⟩ := card_two_other hs hf
  let B := T \ C
  let A := (K \ B).erase g
  have gs := s.small (Finset.mem_sdiff.mp hg).1
  have ns : g ∉ T := (Finset.mem_sdiff.mp hg).2
  have sb : B ⊆ K := (Finset.sdiff_subset.trans (del_subset R {x})).trans s.small
  have ca : C ⊆ A := by
    intro t ht
    have hu := cl.1 ht
    exact Finset.mem_erase.mpr ⟨fun h => ns (h ▸ hu),
      Finset.mem_sdiff.mpr ⟨s.small (del_subset R {x} hu),fun h => (Finset.mem_sdiff.mp h).2 ht⟩⟩
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ h =>
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2)
  have hn : g ∉ B := fun h => ns (Finset.mem_sdiff.mp h).1
  have gu : g ∉ A ∪ B := fun h =>
    (Finset.mem_union.mp h).elim (fun u => Finset.notMem_erase _ _ u) hn
  have gu' : insert g (A ∪ B) = K := by
    unfold A
    rw [← Finset.insert_union,Finset.insert_erase (Finset.mem_sdiff.mpr ⟨gs,hn⟩),
      Finset.sdiff_union_of_subset sb]
  apply False.elim
  apply s.kc.no_single_bridge s.ka.inA ((nonempty_of_mem_comps hc).mono ca) hh hd _ gu gu'
  apply Finset.disjoint_left.mpr
  intro v hv vb
  obtain ⟨t,ht,vt⟩ := in_verts_iff.mp hv
  obtain ⟨nt,ht⟩ := Finset.mem_erase.mp ht
  obtain ⟨tk,tb⟩ := Finset.mem_sdiff.mp ht
  have tv : v ∈ verts T := verts_mono Finset.sdiff_subset vb
  have vx : v ≠ x := fun h => Finset.disjoint_left.mp (disjoint_verts_del _ _) tv (by simp [h])
  apply Finset.disjoint_right.mp (closed_complement_disjoint cl) vb
  by_cases tr : t ∈ R
  · by_cases tt : t ∈ T
    · have tc : t ∈ C := by by_contra h; exact tb (Finset.mem_sdiff.mpr ⟨tt,h⟩)
      exact mem_verts_of_mem tc vt
    have he : t ∈ R \ T := Finset.mem_sdiff.mpr ⟨tr,tt⟩
    rw [eq] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    have tf : t = f := by tauto
    exact hin (Finset.mem_inter.mpr ⟨tf ▸ vt,tv⟩)
  exact hi (Finset.mem_erase.mpr ⟨vx,s.old_mark (Finset.mem_sdiff.mpr ⟨tk,tr⟩) vt
    (verts_mono (del_subset _ _) tv)⟩)

theorem Shed.through (s : Shed K R e I d) (eq : I = {x,y,z}) (dx : deg R x = 2)
    (aim : Aim R x y z) (iso : (isolates R {x}).card = 0) (h3 : I.card = 3) :
    Connected (del R {x}) ∨ Across (del R {x}) (insert {y,z} (linkDemands R (del R {x}))) := by
  let T := del R {x}
  have hx : x ∈ I := by rw [eq]; simp
  have hy : y ∈ I := by rw [eq]; simp
  have hz : z ∈ I := by rw [eq]; simp
  have xy : x ≠ y := by intro h; rw [eq,h] at h3; simp at h3; grind
  have xz : x ≠ z := by intro h; rw [eq,h,Finset.insert_comm z y] at h3; simp at h3; grind
  have sb : ∀ C : sys, y ∈ verts C → z ∈ verts C → I.erase x ⊆ verts C := by
    intro C yc zc v hv
    rw [eq] at hv
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv.2 with h|h|h
    · exact (hv.1 h).elim
    · exact h.symm ▸ yc
    · exact h.symm ▸ zc
  rcases aim with ⟨C,hc,vy,vz,f,hf,h⟩|aim
  · exact Or.inl (s.connected_if dx hc (sb C vy vz) hf h)
  have yt : y ∈ verts T := survives_delete (s.sub hy) xy iso
  have zt : z ∈ verts T := survives_delete (s.sub hz) xz iso
  let A := compOf T y
  let B := compOf T z
  have ha : A ∈ comps T := mem_comps.mpr ⟨y,yt,rfl⟩
  have hb : B ∈ comps T := mem_comps.mpr ⟨z,zt,rfl⟩
  have ya : y ∈ verts A := mem_verts_compOf yt
  have zb : z ∈ verts B := mem_verts_compOf zt
  have hit : ∀ P ∈ linkDemands R T, A ∈ meetingPieces T P ∧ B ∈ meetingPieces T P ∧
      P ⊆ verts A ∪ verts B := by
    intro P hp
    obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp hp
    obtain ⟨⟨u,hu,uy⟩,⟨v,hv,vz⟩,cover⟩ := aim _ hf
    have au := uy.inside ha ya
    have bv := vz.inside hb zb
    refine ⟨meeting_of_mem ha (Finset.mem_inter.mpr ⟨hu,uy.symm.mem⟩) au,
      meeting_of_mem hb (Finset.mem_inter.mpr ⟨hv,vz.symm.mem⟩) bv,?_⟩
    intro t ht
    obtain ⟨tf,tv⟩ := Finset.mem_inter.mp ht
    have tn : t ≠ x := fun h => Finset.disjoint_left.mp (disjoint_verts_del _ _) tv (by simp [h])
    exact Finset.mem_union.mpr ((cover t tf tn).imp (fun h => h.inside ha ya) (fun h => h.inside hb zb))
  by_cases same : A = B
  · left
    rw [← same] at zb
    have pos : (R \ T).Nonempty := Finset.card_pos.mp (by rw [single_loss_eq,dx]; decide)
    obtain ⟨f,hf⟩ := pos
    apply s.connected_if dx ha (sb A ya zb) hf
    have sub := (hit _ (linkDemands_mem.mpr ⟨f,hf,rfl⟩)).2.2
    rwa [← same,Finset.union_self] at sub
  right
  refine ⟨A,B,Finset.Subset.antisymm ?_
    (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩),same,?_⟩
  · intro C hc
    obtain ⟨P,hp,hC⟩ := touch_iff.mp (connected_meeting_links s.c (del_strict (s.sub hx)) hc)
    obtain ⟨t,tp,tc⟩ := met_point hC
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases Finset.mem_union.mp ((hit P hp).2.2 tp) with ta|tb
    · exact Or.inl ((vertex_comp_unique hc tc).symm.trans (vertex_comp_unique ha ta))
    · exact Or.inr ((vertex_comp_unique hc tc).symm.trans (vertex_comp_unique hb tb))
  intro P hP
  rcases Finset.mem_insert.mp hP with rfl|hP
  · exact ⟨meeting_of_mem ha (by simp) ya,meeting_of_mem hb (by simp) zb⟩
  exact ⟨(hit P hP).1,(hit P hP).2.1⟩

#print axioms Shed.through
end PA757.Review.Psi
