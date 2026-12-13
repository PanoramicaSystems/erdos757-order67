module

public import CubicLinks
public import CrossAux

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
A two-component cubic deletion. Order the links with a crossing first.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K D A B : System α}
  {e f g : Finset α} {b : α → ℕ} {x p q r : α}

structure PortOrder (D : System α) (e f g : Finset α) : Prop where
  he : e ∈ D
  hf : f ∈ D
  hg : g ∈ D
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g

namespace PortOrder

omit [DecidableEq α] in
theorem front (t : PortOrder D e f g) : PortOrder D f e g :=
  ⟨t.hf,t.he,t.hg,t.ef.symm,t.fg,t.eg⟩

omit [DecidableEq α] in
theorem back (t : PortOrder D e f g) : PortOrder D e g f :=
  ⟨t.he,t.hg,t.hf,t.eg,t.ef,t.fg.symm⟩

theorem eq (t : PortOrder D e f g) (hc : D.card = 3) : D = {e,f,g} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,t.he,t.hf,t.hg]
  · simp [hc,t.ef,t.eg,t.fg]

theorem first (hc : D.card = 3) (he : e ∈ D) : ∃ f g, PortOrder D e f g := by
  have hp : (D.erase e).card = 2 := by rw [Finset.card_erase_of_mem he,hc]
  obtain ⟨f,g,hfg,h⟩ := Finset.card_eq_two.mp hp
  have hf : f ∈ D.erase e := by rw [h]; simp
  have hg : g ∈ D.erase e := by rw [h]; simp
  obtain ⟨hnf,hf⟩ := Finset.mem_erase.mp hf
  obtain ⟨hng,hg⟩ := Finset.mem_erase.mp hg
  exact ⟨f,g,he,hf,hg,hnf.symm,hng.symm,hfg⟩

end PortOrder

structure BothSides (A B : System α) (e : Finset α) : Prop where
  left : (e ∩ verts A).Nonempty
  right : (e ∩ verts B).Nonempty

theorem BothSides.swap (h : BothSides A B e) : BothSides B A e :=
  ⟨h.right,h.left⟩

structure CubicDual (H K D A B : System α) (b : α → ℕ) (x : α) : Prop where
  ports : CubicPorts H K D b x
  comps_eq : comps K = {A,B}
  ne : A ≠ B

namespace CubicDual

theorem swap (h : CubicDual H K D A B b x) : CubicDual H K D B A b x :=
  ⟨h.ports,h.comps_eq.trans (Finset.pair_comm _ _),h.ne.symm⟩

theorem left (h : CubicDual H K D A B b x) : A ∈ comps K := by rw [h.comps_eq]; simp

theorem right (h : CubicDual H K D A B b x) : B ∈ comps K := h.swap.left

theorem sub (h : CubicDual H K D A B b x) : A ⊆ K :=
  (isClosedIn_of_mem_comps h.left).1

theorem ha (h : CubicDual H K D A B b x) : Allowed A :=
  h.ports.allowed.component h.left

theorem conn (h : CubicDual H K D A B b x) : Connected A :=
  connected_component h.ports.allowed.inA h.left

theorem marks (h : CubicDual H K D A B b x) : Sufficient A (restrictMarks A b) :=
  h.ports.sufficient.component h.left

theorem distinct (h : CubicDual H K D A B b x) : Disjoint (verts A) (verts B) :=
  disjoint_verts_of_comps h.left h.right h.ne

theorem verts_eq (h : CubicDual H K D A B b x) : verts K = verts A ∪ verts B := by
  rw [del_eq_union h.ports.allowed.inA.edges_nonempty h.comps_eq,verts_union]

theorem order (h : CubicDual H K D A B b x) : A.card + 4 ≤ H.card := by
  have hc := sum_card_comps h.ports.allowed.inA.edges_nonempty
  rw [h.comps_eq,Finset.sum_pair h.ne] at hc
  have := h.ports.card
  have := Finset.card_pos.mpr h.swap.conn.1
  omega

theorem budget (h : CubicDual H K D A B b x) : Excess A b + Excess B b ≤ 9 := by
  have hu := h.ports.excess
  have ht := sum_Excess_comps h.ports.allowed.inA b
  rw [h.comps_eq,Finset.sum_pair h.ne] at ht
  rw [ncomp_eq_card_comps,h.comps_eq,Finset.card_pair h.ne] at hu
  omega

theorem total_weight (h : CubicDual H K D A B b x) : weight A b + weight B b = 6 := by
  have ht := sum_weight_comps h.ports.allowed.inA b
  rwa [h.comps_eq,Finset.sum_pair h.ne,h.ports.weight_eq] at ht

theorem classify (h : CubicDual H K D A B b x) (he : e ∈ D) :
    e ⊆ verts A ∨ e ⊆ verts B ∨ BothSides A B e := by
  have hv : ∀ y ∈ e, y ∈ verts A ∨ y ∈ verts B := by
    intro y hy
    have := h.ports.point he hy
    rwa [h.verts_eq,Finset.mem_union] at this
  by_cases ha : (e ∩ verts A).Nonempty
  · by_cases hb : (e ∩ verts B).Nonempty
    · exact Or.inr (Or.inr ⟨ha,hb⟩)
    · exact Or.inl (fun y hy => (hv y hy).resolve_right
        (fun hyp => hb ⟨y,Finset.mem_inter.mpr ⟨hy,hyp⟩⟩))
  · exact Or.inr (Or.inl (fun y hy => (hv y hy).resolve_left
      (fun hyp => ha ⟨y,Finset.mem_inter.mpr ⟨hy,hyp⟩⟩)))

theorem some_crossing (h : CubicDual H K D A B b x) : ∃ e ∈ D, BothSides A B e := by
  classical
  let G := H.filter (fun i => (i ∩ verts A).Nonempty)
  have hs : G ⊆ H := Finset.filter_subset _ _
  have hg : G.Nonempty := by
    obtain ⟨i,hi⟩ := h.conn.1
    obtain ⟨u,hu⟩ := h.ha.inA.edges_nonempty i hi
    exact ⟨i,Finset.mem_filter.mpr ⟨h.ports.sub (h.sub hi),
      ⟨u,Finset.mem_inter.mpr ⟨hu,mem_verts_of_mem hi hu⟩⟩⟩⟩
  have hg' : (H \ G).Nonempty := by
    obtain ⟨i,hi⟩ := h.swap.conn.1
    refine ⟨i,Finset.mem_sdiff.mpr ⟨h.ports.sub (h.swap.sub hi),?_⟩⟩
    intro hiG
    obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hiG).2
    obtain ⟨hui,huA⟩ := Finset.mem_inter.mp hu
    exact Finset.disjoint_left.mp h.distinct huA (mem_verts_of_mem hi hui)
  have hd : Disjoint (H \ G) G :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  have hcut := h.ports.minH.free.2 _ _ hg' hg hd (Finset.sdiff_union_of_subset hs)
  have hn : ¬ verts (H \ G) ∩ verts G ⊆ {x} := by
    intro hp
    have := Finset.card_le_card hp
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨y,hy,hyx⟩ := Finset.not_subset.mp hn
  obtain ⟨hy',hy⟩ := Finset.mem_inter.mp hy
  have hya : y ∉ verts A := by
    intro hyp
    obtain ⟨i,hi,hyi⟩ := in_verts_iff.mp hy'
    obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
    exact hni (Finset.mem_filter.mpr ⟨hi,⟨y,Finset.mem_inter.mpr ⟨hyi,hyp⟩⟩⟩)
  obtain ⟨i,hi,hyi⟩ := in_verts_iff.mp hy
  obtain ⟨hi,u,hu⟩ := Finset.mem_filter.mp hi
  obtain ⟨hui,huA⟩ := Finset.mem_inter.mp hu
  have hni : i ∉ K := fun hiK => hya (mem_verts_of_mem
    ((isClosedIn_of_mem_comps h.left).2 i hiK
      (fun hyp => Finset.disjoint_left.mp hyp hui huA)) hyi)
  have hyK : y ∈ verts K := by
    rw [h.ports.verts_eq]
    exact Finset.mem_erase.mpr ⟨fun hyp => hyx (Finset.mem_singleton.mpr hyp),
      mem_verts_of_mem hi hyi⟩
  have hyB : y ∈ verts B :=
    (Finset.mem_union.mp (h.verts_eq ▸ hyK : y ∈ verts A ∪ verts B)).resolve_left hya
  exact ⟨i ∩ verts K,(h.ports.complete i (Finset.mem_sdiff.mpr ⟨hi,hni⟩)).1,
    ⟨u,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hui,verts_mono h.sub huA⟩,huA⟩⟩,
    ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hyi,hyK⟩,hyB⟩⟩⟩

theorem incomp (h : CubicDual H K D A B b x) (t : PortOrder D e f g)
    (hp : p ∈ e ∩ verts A) (hq : q ∈ f ∩ verts A) (hg : (g ∩ verts B).Nonempty) :
    Incomp A p q := by
  obtain ⟨r,hr⟩ := hg
  obtain ⟨hrg,hrB⟩ := Finset.mem_inter.mp hr
  obtain ⟨W,hw,hrw⟩ := h.ports.component_available B h.right r hrB (h.ports.marked t.hg hrg)
  intro T ht hpq
  apply h.ports.failure
  refine ⟨T ∪ W,Cross.comp_glue h.ports.allowed.inA h.comps_eq h.ne ht hw,fun i hi => ?_⟩
  rw [t.eq h.ports.count] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact ⟨p,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,Finset.mem_union_left _ hpq.1⟩⟩
  · exact ⟨q,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).1,Finset.mem_union_left _ hpq.2⟩⟩
  · exact ⟨r,Finset.mem_inter.mpr ⟨hrg,Finset.mem_union_right _ hrw⟩⟩

end CubicDual
end PA757
