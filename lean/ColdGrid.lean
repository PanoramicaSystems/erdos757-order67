import Restore20
/- Maintaining the chart and using certified minimum covers after one triple is deleted.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}
variable {r' : Row} {log : Grid} {p : link} {marks : ℝ → ℕ}

theorem Chart.drop_edge (c : Chart (insert u H) G n f) (l : G.length = (insert u H : sys).card)
    (new : u ∉ H) (vh : verts (insert u H) = verts H) (he : e ∈ G) (eq : put f e = u) :
    Chart H (G.erase e) n f ∧ (G.erase e).length = H.card := by
  have m : (G.erase e).length = H.card := by
    rw [List.length_erase_of_mem he,l,Finset.card_insert_of_notMem new];omega
  refine ⟨chart ?_ ?_ ?_,m⟩
  · apply Finset.eq_of_subset_of_card_le _ ((build_size ..).trans_eq m)
    intro p hp
    have h : p ∈ build f G := c.eq ▸ Finset.mem_insert_of_mem hp
    obtain ⟨r,hr,rfl⟩ := build_mem.mp h
    have ne : r ≠ e := by rintro rfl; exact new (eq ▸ hp)
    exact build_mem.mpr ⟨r,(List.mem_erase_of_ne ne).mpr hr,rfl⟩
  · exact List.all_eq_true.mpr (fun _ h => List.all_eq_true.mp c.small _ (List.mem_of_mem_erase h))
  rw [← vh,c.onto,Finset.card_image_of_injOn c.inj,Finset.card_range]

theorem Chart.put_change (c : Chart H G n f) (he : e ∈ G) (a : ∀ i < n, g i = f i) :
    put g e = put f e :=
  congrArg List.toFinset (List.map_congr_left (fun i hi => a i (within c.small he hi)))

theorem given_cold (c : Chart H (G.erase e) 17 f) (l : (G.erase e).length = H.card)
    (s : 6 ≤ tau H) (hg : G ∈ six17) (he : e ∈ G) (a : Given H true u)
    (cold : ∀ x ∈ u, ¬ Available H x) :
    ∃ r ∈ pushed G e, put f r = u ∧ ∀ i ∈ r, i < 17 := by
  have b := List.all_eq_true.mp ((Bool.and_eq_true ..).mp
    (List.all_eq_true.mp deletions_test G hg)).2 e he
  obtain ⟨r,hr,eq⟩ := a.row c l
  have sm : ∀ i ∈ r, i < 17 :=
    fun _ h => within (candidates_small _ _) (List.mem_filter.mp hr).1 h
  refine ⟨r,List.mem_filter.mpr ⟨hr,beq_iff_eq.mpr ?_⟩,eq,sm⟩
  by_contra bad
  obtain ⟨k,bit⟩ := bit_nonempty bad
  obtain ⟨i,hi,bw⟩ := hitCols_iff.mp bit
  exact cold (f i) (eq ▸ put_mem.mpr ⟨_,hi,rfl⟩)
    ⟨_,book.from_hit b c s (sm _ hi) bw,selected_put f (sm _ hi) bw⟩

theorem small17 (h : G ∈ six17) : bounded 17 G ∧ G.length = 13 := by
  have w := List.all_eq_true.mp deletions_test _ h
  simp only [deletionTest,Bool.and_eq_true,beq_iff_eq] at w
  exact w.1

theorem family17 (s : Seventeen K) : ∃ G ∈ six17, ∃ f,
    Chart K G 17 f ∧ G.length = K.card := by
  obtain ⟨G,hg,model⟩ := Seventeen.listed s
  obtain ⟨b,l⟩ := small17 hg
  obtain ⟨f,c⟩ := model.chart b s.v.verts.ge
  exact ⟨_,hg,_,c,l.trans s.v.edges.symm⟩

#print axioms given_cold
end PA757.Review.Tables
