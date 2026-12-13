module

public import ArrowBudget

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
All seven displayed triples are distinct, and at least seven supporting
points are lost with them.
-/

@[expose] public section

open E757
namespace PA757

variable {α : Type*} [DecidableEq α] {H : System α}
    {u v w x b y z s t l : α} {A B C D E F G : Finset α}

namespace SevenShape

theorem spare (h : SevenShape H u v w x b y z s l t) (ha : Allowed H)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) :
    t ∉ ({u,x,b} : Finset α) ∧ t ∉ ({v,y,z} : Finset α) ∧ t ∉ ({w,s,l} : Finset α) := by
  have duv := suv _ h.left (by simp) _ h.middle (by simp)
  have duw := suw _ h.left (by simp) _ h.right (by simp)
  have hxy := triple_ne ha.inA.1 h.xy
  have hxs := triple_ne ha.inA.1 h.xs
  refine ⟨?_,?_,?_⟩
  · intro ht
    have he := eq_of_two_common ha.inA.1 h.xy h.left hxy.2.1
      (by simp) (by simp) (by simp) ht
    exact Finset.disjoint_left.mp duv (show z ∈ _ by rw [← he]; simp) (by simp)
  · intro ht
    have he := eq_of_two_common ha.inA.1 h.xy h.middle hxy.2.2
      (by simp) (by simp) (by simp) ht
    exact Finset.disjoint_left.mp duv (show x ∈ _ by simp) (by rw [← he]; simp)
  · intro ht
    have he := eq_of_two_common ha.inA.1 h.xs h.right hxs.2.2
      (by simp) (by simp) (by simp) ht
    exact Finset.disjoint_left.mp duw (show b ∈ _ by simp) (by rw [← he]; simp)

theorem internal_card (h : SevenShape H u v w x b y z s l t) (ha : Allowed H)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) (svw : SepLeaves H v w) :
    ({u,x,v,y,w,s,t} : Finset α).card = 7 := by
  have huv := suv _ h.left (by simp) _ h.middle (by simp)
  have huw := suw _ h.left (by simp) _ h.right (by simp)
  have hvw := svw _ h.middle (by simp) _ h.right (by simp)
  obtain ⟨ht₁,ht₂,ht₃⟩ := h.spare ha suv suw
  have dx := (triple_ne ha.inA.1 h.left).1
  have dy := (triple_ne ha.inA.1 h.middle).1
  have ds := (triple_ne ha.inA.1 h.right).1
  simp only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left,Finset.mem_insert,
    Finset.mem_singleton,not_or] at huv huw hvw ht₁ ht₂ ht₃
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    grind

theorem card_seven (hab : A ≠ B) (hac : A ≠ C) (had : A ≠ D)
    (hae : A ≠ E) (haf : A ≠ F) (hag : A ≠ G) (hbc : B ≠ C)
    (hbd : B ≠ D) (hbe : B ≠ E) (hbf : B ≠ F) (hbg : B ≠ G)
    (hcd : C ≠ D) (hce : C ≠ E) (hcf : C ≠ F) (hcg : C ≠ G)
    (hde : D ≠ E) (hdf : D ≠ F) (hdg : D ≠ G) (hef : E ≠ F) (heg : E ≠ G)
    (hfg : F ≠ G) : ({A,B,C,D,E,F,G} : System α).card = 7 := by
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    grind

def rows (u v w x b y z s l t : α) : System α :=
  {{u,x,b},{v,y,z},{w,s,l},{x,y,s},{x,z,t},{b,s,t},{y,l,t}}

theorem rows_sub (h : SevenShape H u v w x b y z s l t) : rows u v w x b y z s l t ⊆ H := by
  intro f hf
  simp only [rows,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.left
  · exact h.middle
  · exact h.right
  · exact h.core
  · exact h.xy
  · exact h.xs
  · exact h.ys

theorem rows_cover (u v w x b y z s l t : α) :
    IsTransversal (rows u v w x b y z s l t) {x,y,s} := by
  intro f hf
  simp only [rows,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨x,by simp⟩
  · exact ⟨y,by simp⟩
  · exact ⟨s,by simp⟩
  · exact ⟨x,by simp⟩
  · exact ⟨x,by simp⟩
  · exact ⟨s,by simp⟩
  · exact ⟨y,by simp⟩

theorem rows_points (u v w x b y z s l t : α) :
    verts (rows u v w x b y z s l t) ⊆ {u,x,v,y,w,s,t} ∪ {b,z,l} := by
  intro p hp
  obtain ⟨f,hf,hpf⟩ := in_verts_iff.mp hp
  simp only [rows,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] at hpf ⊢
    grind

theorem internal_sub (h : SevenShape H u v w x b y z s l t) :
    ({u,x,v,y,w,s,t} : Finset α) ⊆ verts H := by
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mem_verts_of_mem h.left (by simp)
  · exact mem_verts_of_mem h.left (by simp)
  · exact mem_verts_of_mem h.middle (by simp)
  · exact mem_verts_of_mem h.middle (by simp)
  · exact mem_verts_of_mem h.right (by simp)
  · exact mem_verts_of_mem h.right (by simp)
  · exact mem_verts_of_mem h.xy (by simp)

omit [DecidableEq α] in
theorem row_ne {p : α} (hn : p ∉ A) (hp : p ∈ B) : A ≠ B :=
  fun h => hn (h.symm ▸ hp)

omit [DecidableEq α] in
theorem row_ne' {p : α} (hp : p ∈ A) (hn : p ∉ B) : A ≠ B :=
  fun h => hn (h ▸ hp)

end SevenShape
end PA757
