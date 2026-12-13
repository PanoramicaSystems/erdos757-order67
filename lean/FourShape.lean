import FourLeft
/- Explicit charts for the four remaining triples.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables

def starGrid : Grid := [[0,3,4],[1,5,6],[2,7,8],[0,1,2]]
def triangleGrid : Grid := [[0,1,3],[0,2,4],[1,2,5],[6,7,8]]
def singlesGrid : Grid := [[0,1,2],[3,4,5],[6,7,8]]
noncomputable def label (l : List ℝ) (i : ℕ) : ℝ := l[i]?.getD 0

variable {K : sys} {a b c d : link}
theorem distrib (a b c : link) : (a ∪ b) ∩ c = a ∩ c ∪ b ∩ c := by
  ext; simp only [Finset.mem_inter, Finset.mem_union]; tauto

namespace FourLeft
variable (h : FourLeft K)
include h

theorem arm (eq : K = {a,b,c,d}) (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) :
    (a ∩ d).Nonempty ∧ 9 ≤ (verts K).card := by
  have ha : a ∈ K := by simp [eq]
  have hb : b ∈ K := by simp [eq]
  have hc : c ∈ K := by simp [eq]
  have hd : d ∈ K := by simp [eq]
  have sub : a ∪ (b ∪ c) ⊆ verts K := Finset.union_subset (edge_subset_verts ha)
    (Finset.union_subset (edge_subset_verts hb) (edge_subset_verts hc))
  have nine : (a ∪ (b ∪ c)).card = 9 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),
      Finset.card_union_of_disjoint bc,h.lin.card3 _ ha,h.lin.card3 _ hb,h.lin.card3 _ hc]
  have same := Finset.eq_of_subset_of_card_le sub (h.n.trans nine.ge)
  refine ⟨?_,nine ▸ Finset.card_le_card sub⟩
  have dd := edge_subset_verts hd
  rw [← same] at dd
  have bd := h.lin.linear _ hb _ hd (h.different (perm eq (b:=a) (c:=c) (fun _ => by tauto)))
  have cd := h.lin.linear _ hc _ hd (h.different (perm eq (b:=a) (c:=b) (fun _ => by tauto)))
  have hcard := h.lin.card3 _ (show d ∈ K by simp [eq])
  have hsum := Finset.card_union_le (a ∩ d) ((b ∩ d) ∪ (c ∩ d))
  have := Finset.card_union_le (b ∩ d) (c ∩ d)
  have hsize : ((a ∩ d) ∪ (b ∩ d ∪ c ∩ d)).card = 3 := by
    rw [← distrib,← distrib,Finset.inter_eq_right.mpr dd,hcard]
  exact Finset.card_pos.mp (by omega)

theorem star (s : ThreeApart K) : Model starGrid K ∧ 9 ≤ (verts K).card := by
  obtain ⟨a,b,c,d,eq,ab,ac,bc⟩ := s
  obtain ⟨⟨p,hp⟩,size⟩ := h.arm eq ab ac bc
  obtain ⟨q,hq⟩ := (h.arm (perm eq (d:=d) (fun _ => by tauto)) ab.symm bc ac).1
  obtain ⟨r,hr⟩ := (h.arm (perm eq (d:=d) (fun _ => by tauto)) ac.symm bc.symm ab).1
  obtain ⟨pa,pd⟩ := Finset.mem_inter.mp hp
  obtain ⟨qb,qd⟩ := Finset.mem_inter.mp hq
  obtain ⟨rc,rd⟩ := Finset.mem_inter.mp hr
  have pq : p ≠ q := fun e => Finset.disjoint_left.mp ab pa (e.symm ▸ qb)
  have pr : p ≠ r := fun e => Finset.disjoint_left.mp ac pa (e.symm ▸ rc)
  have qr : q ≠ r := fun e => Finset.disjoint_left.mp bc qb (e.symm ▸ rc)
  have h3d := h.lin.card3 d (by simp [eq])
  have ed : d = {p,q,r} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,pd,qd,rd]
    rw [Finset.card_insert_of_notMem (by simp [pq,pr]),Finset.card_pair qr,h3d]
  obtain ⟨i,j,_,_,_,ea⟩ := exists_eq_triple (h.lin.card3 a (by simp [eq])) pa
  obtain ⟨k,l,_,_,_,eb⟩ := exists_eq_triple (h.lin.card3 b (by simp [eq])) qb
  obtain ⟨m,n,_,_,_,ec⟩ := exists_eq_triple (h.lin.card3 c (by simp [eq])) rc
  refine ⟨⟨label [p,q,r,i,j,k,l,m,n],?_⟩,size⟩
  rw [eq,ea,eb,ec,ed]
  simp only [starGrid,build_cons,build_nil,put_cons,put_empty]
  rfl

theorem triangle_size (eq : K = {a,b,c,d}) (ab : ¬ Disjoint a b) (ac : ¬ Disjoint a c)
    (bc : ¬ Disjoint b c) : 9 ≤ (verts K).card := by
  have ha : a ∈ K := by simp [eq]
  have hb : b ∈ K := by simp [eq]
  have hc : c ∈ K := by simp [eq]
  have hd : d ∈ K := by simp [eq]
  have ad := (h.apart (perm eq (a:=a) (d:=c) (b:=d) (c:=b) (fun _ => by tauto))).resolve_right bc
  have bd := (h.apart (perm eq (a:=a) (d:=d) (b:=c) (c:=b) (fun _ => by tauto))).resolve_left ac
  have cd := (h.apart eq).resolve_left ab
  have sub : a ∪ b ∪ c ∪ d ⊆ verts K := Finset.union_subset
    (Finset.union_subset (Finset.union_subset (edge_subset_verts ha) (edge_subset_verts hb))
      (edge_subset_verts hc)) (edge_subset_verts hd)
  have v := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨ad,bd⟩,cd⟩)] at v
  have := h.lin.linear _ ha _ hb (h.different (perm eq (b:=c) (c:=d) (fun _ => by tauto)))
  have := h.lin.linear _ ha _ hc (h.different (perm eq (b:=b) (c:=d) (fun _ => by tauto)))
  have := h.lin.linear _ hb _ hc (h.different (perm eq (b:=a) (c:=d) (fun _ => by tauto)))
  have h' := Finset.card_union_add_card_inter (a ∪ b) c
  rw [distrib] at h'
  have := Finset.card_union_le (a ∩ c) (b ∩ c)
  have := Finset.card_union_add_card_inter a b
  have := h.lin.card3 _ ha
  have := h.lin.card3 _ hb
  have := h.lin.card3 _ hc
  have := h.lin.card3 _ hd
  omega

end FourLeft
#print axioms FourLeft.star
end PA757.Review.Tables
