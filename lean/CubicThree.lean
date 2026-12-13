module

public import CubicOneTwo
public import LowCubic
public import TripleAPI

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
When all three links cross, the three incompatible contacts on each
side force the forbidden five-edge configuration.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H K D A B : System α}
  {e f g : Finset α} {b : α → ℕ} {x p q r : α}

theorem CubicPorts.old_ne (h : CubicPorts H K D b x)
    (he : e ∈ D) (hf : f ∈ D) (hef : e ≠ f) : insert x e ≠ insert x f := by
  have hxe : x ∉ e := fun hyp => h.xnot (h.point he hyp)
  have hxf : x ∉ f := fun hyp => h.xnot (h.point hf hyp)
  intro heq
  apply hef
  simpa [hxe,hxf] using congrArg (fun t : Finset α => t.erase x) heq

namespace CubicDual

theorem three_side (h : CubicDual H K D A B b x) (tri : TripleBound α H.card)
    (t : PortOrder D e f g) (ce : BothSides A B e) (cf : BothSides A B f)
    (cg : BothSides A B g)
    (hp : p ∈ e ∩ verts A) (hq : q ∈ f ∩ verts A) (hr : r ∈ g ∩ verts A) :
    3 ≤ weight A b ∧
      (weight A b = 3 → Excess A b ≤ 6 → 3 ≤ Excess A b ∧ {p,q,r} ∈ H) := by
  have ipq := h.incomp t hp hq cg.right
  have ipr := h.incomp t.back hp hr cf.right
  have iqr := h.incomp t.front.back hq hr ce.right
  obtain ⟨hpe,hpa⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqf,hqa⟩ := Finset.mem_inter.mp hq
  obtain ⟨hrg,hra⟩ := Finset.mem_inter.mp hr
  have hpq := h.ports.ne_of_links t.he t.hf t.ef hpe hqf
  have hpr := h.ports.ne_of_links t.he t.hg t.eg hpe hrg
  have hqr := h.ports.ne_of_links t.hf t.hg t.fg hqf hrg
  have bp := h.ports.marked t.he hpe
  have bq := h.ports.marked t.hf hqf
  have br := h.ports.marked t.hg hrg
  refine ⟨weight_three_points hpa hqa hra hpq hpr hqr bp bq br,?_⟩
  intro hw hu
  have ha1 := tri h.ha h.conn h.marks h.order (by rwa [excess_restrict])
    (by rwa [weight_restrict]) hpa hqa hra hpq hpr hqr
    (by rwa [restrictMarks_apply hpa]) (by rwa [restrictMarks_apply hqa])
    (by rwa [restrictMarks_apply hra])
    ((deg_mono h.sub _).trans (h.ports.small t.he hpe))
    ((deg_mono h.sub _).trans (h.ports.small t.hf hqf))
    ((deg_mono h.sub _).trans (h.ports.small t.hg hrg)) ipq ipr iqr
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ha1
  have hiA : i ∈ A := by rw [hi]; simp
  have hi3 := h.ha.inA.1.card3 i hiA
  constructor
  · rw [Excess_eq,hw,ncomp_of_mem_comps h.left,hi,U_singleton hi3]
    norm_num
  · have hsub : ({p,q,r} : Finset α) ⊆ verts A := by
      simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hpa,hqa,hra]
    rw [hi,verts_singleton] at hsub
    rw [Finset.eq_of_subset_of_card_le hsub (by simp [hi3,hpq,hpr,hqr])]
    exact h.ports.sub (h.sub hiA)

theorem three_cross (h : CubicDual H K D A B b x) (tri : TripleBound α H.card)
    (t : PortOrder D e f g) (ce : BothSides A B e) (cf : BothSides A B f)
    (cg : BothSides A B g) : False := by
  obtain ⟨p,hp,p',hp',rfl⟩ := h.endpoints t.he ce
  obtain ⟨q,hq,q',hq',rfl⟩ := h.endpoints t.hf cf
  obtain ⟨r,hr,r',hr',rfl⟩ := h.endpoints t.hg cg
  obtain ⟨wa,ha⟩ := h.three_side tri t ce cf cg
    (Finset.mem_inter.mpr ⟨by simp,hp⟩) (Finset.mem_inter.mpr ⟨by simp,hq⟩)
    (Finset.mem_inter.mpr ⟨by simp,hr⟩)
  obtain ⟨wb,hb⟩ := h.swap.three_side tri t ce.swap cf.swap cg.swap
    (Finset.mem_inter.mpr ⟨by simp,hp'⟩) (Finset.mem_inter.mpr ⟨by simp,hq'⟩)
    (Finset.mem_inter.mpr ⟨by simp,hr'⟩)
  have hw := h.total_weight
  specialize ha (by omega)
  specialize hb (by omega)
  have ea : 3 ≤ Excess A b := by
    by_contra! hn
    exact hn.not_ge (ha (by omega)).1
  have eb : 3 ≤ Excess B b := by
    by_contra! hn
    exact hn.not_ge (hb (by omega)).1
  have hu := h.budget
  have hs : Star3 H x p p' q q' r r' := star3_of_edges h.ports.degree
    (h.ports.old _ t.he) (h.ports.old _ t.hf) (h.ports.old _ t.hg)
    (h.ports.old_ne t.he t.hf t.ef) (h.ports.old_ne t.he t.hg t.eg)
    (h.ports.old_ne t.hf t.hg t.fg)
  exact not_both_triples h.ports.minH.inA hs (ha (by omega)).2 (hb (by omega)).2

theorem impossible [Infinite α] (h : CubicDual H K D A B b x) (tri : TripleBound α H.card) :
    False := by
  obtain ⟨e,he,ce⟩ := h.some_crossing
  obtain ⟨f,g,t⟩ := PortOrder.first h.ports.count he
  rcases h.classify t.hf with hf|hf|cf <;> rcases h.classify t.hg with hg|hg|cg
  · exact h.no_two_inside t ce hf hg
  · exact h.one_cross t ce hf hg
  · exact h.two_cross t ce hf cg
  · exact h.swap.one_cross t ce.swap hf hg
  · exact h.swap.no_two_inside t ce.swap hf hg
  · exact h.swap.two_cross t ce.swap hf cg.swap
  · exact h.two_cross t.back ce hg cf
  · exact h.swap.two_cross t.back ce.swap hg cf.swap
  · exact h.three_cross tri t ce cf cg

end CubicDual
end PA757
