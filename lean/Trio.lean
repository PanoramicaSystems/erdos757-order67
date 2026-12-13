import Strip
/- Three disjoint pair requests and a retained leaf.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

structure Trio (H D : sys) (b : ℝ → ℕ) : Prop where
  a : Allowed H
  s : Sufficient H b
  lm : LowMarks H b
  used : UsesMarks H b D
  count : D.card = 3
  pair : ∀ e ∈ D, e.card = 2
  dis : ∀ e ∈ D, ∀ f ∈ D, e ≠ f → Disjoint e f
  free : FreePairs H D
  bad : ¬ CanMeet H D
  w : weight H b = 6

structure Post (K T D : sys) (b : ℝ → ℕ) (u : ℝ) : Prop extends Trio T D b where
  ka : Allowed K
  kc : CutFree K
  leaf : deg T u = 1
  hv : u ∈ verts D
  high : deg K u = 3
  loc : Connected T ∨ Across T D
  sub : T ⊆ K
  price : cost T b ≤ val K + 173
  small : T.card + 5 = K.card
  drop : tau T + 2 = tau K
  gone : (verts T).card + 4 = (verts K).card
  close : Narrow K (verts K \ verts T) 1

theorem triple_dis (he : e.card = 2) (hf : f.card = 2) (hg : g.card = 2)
    (ef : Disjoint e f) (eg : Disjoint e g) (fg : Disjoint f g) :
    ({e,f,g}:sys).card = 3 ∧ (∀ p ∈ ({e,f,g}:sys), p.card = 2) ∧
    ∀ p ∈ ({e,f,g}:sys), ∀ q ∈ ({e,f,g}:sys), p ≠ q → Disjoint p q := by
  have defg : f ≠ g := by
    intro h; subst f
    simp at fg
    simp [fg] at hg
  have efg : e ∉ ({f,g}:sys) := by
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · simp at ef; simp [ef] at he
    · simp at eg; simp [eg] at he
  refine ⟨by rw [Finset.card_insert_of_notMem efg,Finset.card_pair defg],?_,?_⟩
  · simp [he,hf,hg]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) ne <;> first | contradiction | assumption | exact ef.symm | exact eg.symm | exact fg.symm

theorem Shed.post (s : Shed K R e I d) (l : Light M N) (he : Prior M)
    (hm : K.card ≤ M) (hn : K.card ≤ N) (v : val K ≤ 52)
    (g : Marks R I) (h3 : I.card = 3) (eq : I = {x,y,z}) (dx : deg R x = 2)
    (aim : Aim R x y z) :
    ∃ T D b u, Post K T D b u := by
  let T := del R {x}
  let O : link := {y,z}
  let D := insert O (linkDemands R T)
  let b := remark R T (pins I)
  have hx : x ∈ I := by rw [eq]; simp
  have xy : x ≠ y := by intro h; rw [eq,h] at h3; simp at h3; grind
  have xz : x ≠ z := by intro h; rw [eq,h,Finset.insert_comm z y] at h3; simp at h3; grind
  have yz : y ≠ z := by intro h; rw [eq,h] at h3; simp at h3; grind
  have oi : O ⊆ I := by rw [eq]; exact Finset.subset_insert _ _
  have ne : ∀ w ∈ O, x ≠ w := by simp [O,xy,xz]
  obtain ⟨iso,-⟩ := s.clean l he hm hn v g h3 hx dx
  have os : O ⊆ verts T := fun w hw => survives_delete (s.sub (oi hw)) (ne _ hw) iso
  have sb : T ⊆ R := del_subset _ _
  have sep : ∀ P ∈ linkDemands R T, Disjoint O P := by
    rintro P hP
    obtain ⟨f,hf,rfl⟩ := linkDemands_mem.mp hP
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      g.sep _ hx _ (oi hw) (ne _ hw) (adj_iff_incident.mpr
        ⟨ne _ hw,f,(Finset.mem_sdiff.mp hf).1,single_lost_mem hf,(Finset.mem_inter.mp hw').1⟩)
  obtain ⟨P,Q,pq,hp,hq,dis⟩ := degree_two_links s.a.inA (s.sub hx) dx iso
  change linkDemands R T = _ at pq
  have hh := triple_dis (Finset.card_pair yz) hp hq (sep P (by rw [pq];simp))
    (sep Q (by rw [pq];simp)) dis
  have hd : D = {O,P,Q} := by unfold D; rw [pq]
  have ht : tau T = tau R := tau_del_of_forced s.a.inA.edges_nonempty
    (fun U hu h => s.cold x hx ⟨U,hu,h⟩)
  have tr : Trio T D b := by
    refine ⟨s.a.mono sb,s.light_marks.1.remark sb,s.light_marks.2.remarkable s.a sb,
      link_extra_marks R os (fun _ h => pins_pos.mpr (oi h)),hd.symm ▸ hh.1,hd.symm ▸ hh.2.1,
      hd.symm ▸ hh.2.2,?_,no_lift_unavailable ht (fun w h => s.cold w (oi h)),
      s.triple_size h3 hx dx iso⟩
    intro a ha h2 p hp q hq adj
    rcases Finset.mem_insert.mp ha with rfl|ha
    · obtain ⟨pn,t,ht,hpt,hqt⟩ := adj_iff_incident.mp adj
      exact g.sep p (oi hp) q (oi hq) pn (adj_iff_incident.mpr ⟨pn,t,sb ht,hpt,hqt⟩)
    exact linkDemands_nonadj s.a.inA sb ha hp hq adj
  obtain ⟨u,hu,bu,du⟩ := s.dup h3
  have xu : x ≠ u := by intro h; subst x; omega
  have ou : u ∈ O := (Finset.mem_insert.mp (eq ▸ hu : u ∈ insert x O)).resolve_left xu.symm
  have high : deg K u = 3 := by
    rw [s.marked,remark_apply (s.sub hu),Pi.zero_apply,zero_add] at bu
    rw [deg_split s.small,bu,du]
  obtain ⟨tc,mc,nc,_,pc⟩ := s.deletion hx dx h3
  rw [iso,add_zero] at nc
  simp only [iso,Nat.cast_zero,mul_zero,add_zero] at pc
  refine ⟨T,D,b,u,tr,s.ka,s.kc,(nonadj_deg xu (g.sep _ hx _ hu xu)).trans du,
    mem_verts_of_mem (Finset.mem_insert_self O _) ou,high,s.through eq dx aim iso h3,
    sb.trans s.small,pc,mc.symm,tc.symm,nc.symm,?_⟩
  have incl : verts K \ verts T ⊆ insert x e := by
    intro a ha
    obtain ⟨ak,at'⟩ := Finset.mem_sdiff.mp ha
    by_cases ar : a ∈ verts R
    · exact Finset.mem_insert.mpr (.inl (by by_contra an; exact at' (survives_delete ar (Ne.symm an) iso)))
    exact Finset.mem_insert_of_mem (s.gone ▸ (Finset.mem_sdiff.mpr ⟨ak,ar⟩ : a ∈ verts K \ verts R))
  exact fun U hU => (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) incl)).trans (s.common hx U hU)

#print axioms Shed.post
end PA757.Review.Psi
