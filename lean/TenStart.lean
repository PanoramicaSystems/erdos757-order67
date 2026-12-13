import FourShape
/- Triangle case, and deletion of a cubic or high point from the ten.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

theorem FourLeft.triangle (h : FourLeft K) (s : ThreeTouch K) :
    Model triangleGrid K ∧ 9 ≤ (verts K).card := by
  obtain ⟨a,b,c,d,eq,ab,ac,bc⟩ := s
  have size := h.triangle_size eq ab ac bc
  obtain ⟨p,pa,pb⟩ := Finset.not_disjoint_iff.mp ab
  obtain ⟨q,qa,qc⟩ := Finset.not_disjoint_iff.mp ac
  obtain ⟨r,rb,rc⟩ := Finset.not_disjoint_iff.mp bc
  have pq : p ≠ q := fun e => h.not_three eq pa pb (e.symm ▸ qc)
  have pr : p ≠ r := fun e => h.not_three eq pa pb (e.symm ▸ rc)
  have qr : q ≠ r := fun e => h.not_three eq qa (e.symm ▸ rb) qc
  obtain ⟨i,_,_,ea⟩ := exists_third h.lin (show a ∈ K by simp [eq]) pa qa pq
  obtain ⟨j,_,_,eb⟩ := exists_third h.lin (show b ∈ K by simp [eq]) pb rb pr
  obtain ⟨k,_,_,ec⟩ := exists_third h.lin (show c ∈ K by simp [eq]) qc rc qr
  obtain ⟨u,v,w,_,_,_,ed⟩ := Finset.card_eq_three.mp (h.lin.card3 d (by simp [eq]))
  refine ⟨⟨label [p,q,r,i,j,k,u,v,w],?_⟩,size⟩
  rw [eq,ea,eb,ec,ed]
  simp only [triangleGrid,build_cons,build_nil,put_cons,put_empty]
  rfl

theorem FourLeft.base (h : FourLeft K) :
    ∃ G, (G = starGrid ∨ G = triangleGrid) ∧ ∃ f, Chart K G 9 f := by
  rcases h.shapes with a|a
  · obtain ⟨r,s⟩ := h.star a
    exact ⟨_,.inl rfl,r.chart (by decide) s⟩
  obtain ⟨r,s⟩ := h.triangle a
  exact ⟨_,.inr rfl,r.chart (by decide) s⟩

theorem singles_chart (lin : IsL3 K) (m : K.card = 3) (n : 9 ≤ (verts K).card) :
    ∃ f, Chart K singlesGrid 9 f := by
  obtain ⟨a,b,c,_,_,_,eq⟩ := Finset.card_eq_three.mp m
  obtain ⟨p,q,r,_,_,_,ea⟩ := Finset.card_eq_three.mp (lin.card3 a (by simp [eq]))
  obtain ⟨i,j,k,_,_,_,eb⟩ := Finset.card_eq_three.mp (lin.card3 b (by simp [eq]))
  obtain ⟨u,v,w,_,_,_,ec⟩ := Finset.card_eq_three.mp (lin.card3 c (by simp [eq]))
  refine ⟨label [p,q,r,i,j,k,u,v,w],chart ?_ (by decide) n⟩
  rw [eq,ea,eb,ec]
  simp only [singlesGrid,build_cons,build_nil,put_cons,put_empty]
  rfl

theorem ten_cubic (a : InA H) (d : Subcubic H) (v : Vector H 10 7 4) :
    ∃ x, deg H x = 3 ∧ FourLeft (del H {x}) := by
  have ex : ∃ x ∈ verts H, deg H x = 3 := by
    by_contra! bad
    have := Finset.sum_le_sum (s:=verts H) (f:=deg H) (g:=fun _ => 2)
      (fun x hx => by have := d x;have := bad x hx;omega)
    rw [sum_deg_eq a.1,Finset.sum_const,smul_eq_mul,v.verts,v.edges] at this
    omega
  obtain ⟨x,hx,dx⟩ := ex
  have hv := card_verts_eq_del (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.card_singleton,v.verts] at hv
  have hm := card_eq_card_del_add_deg H x
  have ht := tau_le_tau_del_add_one a.edges_nonempty x
  rw [v.edges] at hm
  rw [v.cover] at ht
  exact ⟨x,dx,(a.mono (del_subset _ _)).1,by omega,by omega,by omega⟩

theorem ten_high (a : Admissible H) (b : slack H = 0) (n : (verts H).card = 10)
    (m : H.card = 7) (d : deg H x = 4) :
    ∃ f, Chart (del H {x}) singlesGrid 9 f := by
  have dx := (raised a (by omega) d)
  exact singles_chart (a.ha.mono dx.sub).1 (by have := dx.count;omega) (by have := dx.order;omega)

#print axioms ten_cubic
#print axioms ten_high
end PA757.Review.Tables
