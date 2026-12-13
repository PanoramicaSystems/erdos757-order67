module

public import FourCost

/-!
Pan Arabica Systems, private, 12 December 2026.
Counting and removing the eight triples through the marks.
-/
@[expose] public section
open E757
namespace PA757.Four

variable {α : Type*} [DecidableEq α] {H : System α} {I : Finset α}
    {i j k l a b c d e f x y z u v w : α} {M : ℕ}

namespace Marks
variable (g : Marks H I)
include g

theorem row (r : Col H I i a b) (s : Col H I i c d) (ac : a ≠ c) (ad : a ≠ d) :
    deg H i = 2 ∧ ∀ e ∈ H, i ∈ e → e = {i,a,b} ∨ e = {i,c,d} := by
  have ai : a ≠ i := (triple_ne g.linear r.2).1.symm
  have ne : ({i,a,b} : Finset α) ≠ {i,c,d} := by
    intro eq
    have ha : a ∈ ({i,c,d} : Finset α) := eq ▸ (show a ∈ ({i,a,b} : Finset α) by simp)
    simp [ai,ac,ad] at ha
  exact ⟨le_antisymm (g.low i r.1) (two_le_deg r.2 s.2 (by simp) (by simp) ne),
    fun _ => eq_of_two_of_deg (g.low i r.1) r.2 s.2 (by simp) (by simp) ne⟩

theorem saturated (r : Col H I i x a) (s : Col H I j x b) (t : Col H I k x c)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : x ∈ isolates H I := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨mem_verts_of_mem r.2 (by simp),?_⟩,g.outside r⟩
  intro hx
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  obtain ⟨hH,hd⟩ := Finset.mem_filter.mp he
  have hd' := Finset.disjoint_left.mp hd
  rcases eq_of_three_of_deg (g.subcubic x) r.2 s.2 t.2 (by simp) (by simp) (by simp)
    (g.different r s ij) (g.different r t ik) (g.different s t jk) hH hxe with eq|eq|eq
  · exact hd' (show i ∈ e by rw [eq]; simp) r.1
  · exact hd' (show j ∈ e by rw [eq]; simp) s.1
  · exact hd' (show k ∈ e by rw [eq]; simp) t.1

theorem lost_count (hd : ∀ x ∈ I, deg H x = 2) (hc : I.card = 4) :
    8 ≤ (H \ del H I).card := by
  have he : (∑ x ∈ I, deg H x) = 8 := by
    rw [Finset.sum_congr rfl hd,Finset.sum_const,hc]
    rfl
  let F := H \ del H I
  have hm : (∑ x ∈ I, deg F x) = 8 := by
    apply Eq.trans _ he
    apply Finset.sum_congr rfl
    intro x hx
    have ha := deg_split (del_subset H I) x
    rw [deg_zero_of_not_mem (fun h => Finset.disjoint_left.mp
      (disjoint_verts_del H I) h hx), zero_add] at ha
    exact ha.symm
  rw [← hm]
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _e ∈ F, 1 := by
      apply Finset.sum_le_sum
      intro e heF
      rw [← Finset.card_filter, Finset.card_le_one]
      intro x hx y hy
      obtain ⟨hxi,hxe⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyi,hye⟩ := Finset.mem_filter.mp hy
      exact Classical.byContradiction fun xy => g.sep x hxi y hyi xy
        (adj_iff_incident.mpr ⟨xy,e,(Finset.mem_sdiff.mp heF).1,hxe,hye⟩)
    _ = _ := by simp [F]

end Marks

private theorem sub_four {U : Finset α} (hi : i ∈ U) (hj : j ∈ U)
    (hk : k ∈ U) (hl : l ∈ U) : ({i,j,k,l} : Finset α) ⊆ U :=
  Finset.insert_subset_iff.mpr ⟨hi, Finset.insert_subset_iff.mpr
    ⟨hj,Finset.insert_subset_iff.mpr ⟨hk,Finset.singleton_subset_iff.mpr hl⟩⟩⟩

private theorem card_four (h : D4 i j k l) : ({i,j,k,l} : Finset α).card = 4 :=
  Finset.card_eq_four.mpr ⟨i,j,k,l,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,rfl⟩

private theorem link {T U : Finset α}
    (hi : i ∈ I) (h : a ∈ T ∨ b ∈ T)
    (ha : a ∈ verts (del H I) → a ∈ U) (hb : b ∈ verts (del H I) → b ∈ U) :
    (({i,a,b} : Finset α) ∩ T).Nonempty ∧
    ∀ x ∈ ({i,a,b} : Finset α), x ∈ verts (del H I) → x ∈ U := by
  constructor
  · rcases h with ha'|hb'
    · exact ⟨a,Finset.mem_inter.mpr ⟨by simp,ha'⟩⟩
    · exact ⟨b,Finset.mem_inter.mpr ⟨by simp,hb'⟩⟩
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact (Finset.disjoint_left.mp (disjoint_verts_del H I) hx' hi).elim
  · exact ha hx'
  · exact hb hx'

theorem Residue.nonsep (r : Residue H I M) (g : Marks H I) : False := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,h₄,a,b,c,d,e,f,h₆,ia,ic,ja,jb,kb,ke,lc,ld⟩ := r.block g
  have hI := Finset.eq_of_subset_of_card_le (sub_four hi hj hk hl)
    (by rw [card_four h₄,r.card])
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := h₄
  obtain ⟨ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef⟩ := h₆
  obtain ⟨di,ri⟩ := g.row ia ic ac ad
  obtain ⟨dj,rj⟩ := g.row ja jb ab ae
  obtain ⟨dk,rk⟩ := g.row kb ke be bf
  obtain ⟨dl,rl⟩ := g.row lc ld cd cf
  have bi := g.saturated (g.graph.rev ia) jb kb ij ik jk
  have ci := g.saturated ic (g.graph.rev ja) lc ij il jl
  have di' := g.saturated (g.graph.rev ic) (g.graph.rev kb) ld ik il kl
  have ei := g.saturated (g.graph.rev jb) ke (g.graph.rev lc) jk jl kl
  have his : 4 ≤ (isolates H I).card := by
    rw [← card_four (show D4 b c d e from ⟨bc,bd,be,cd,ce,de⟩)]
    exact Finset.card_le_card (sub_four bi ci di' ei)
  have hh : 8 ≤ (H \ del H I).card := by
    apply g.lost_count _ r.card
    intro x hx
    rw [← hI] at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have bar : ∀ {x}, x ∈ isolates H I → x ∈ verts (del H I) → x ∈ ({a,f} : Finset α) :=
    fun hx h => ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 h).elim
  have row : ∀ t ∈ H \ del H I, (t ∩ {a,d,e}).Nonempty ∧
      ∀ x ∈ t, x ∈ verts (del H I) → x ∈ ({a,f} : Finset α) := by
    intro t ht
    obtain ⟨htH,htF⟩ := Finset.mem_sdiff.mp ht
    have hn : ¬ Disjoint t I := fun hs => htF (Finset.mem_filter.mpr ⟨htH,hs⟩)
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp hn
    rw [← hI] at hp'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp'
    rcases hp' with rfl|rfl|rfl|rfl
    · rcases ri t htH hp with rfl|rfl
      · exact link hi (by simp) (by simp) (bar bi)
      · exact link hi (by simp) (bar ci) (bar di')
    · rcases rj t htH hp with rfl|rfl
      · exact link hj (by simp) (by simp) (bar ci)
      · exact link hj (by simp) (bar bi) (bar ei)
    · rcases rk t htH hp with rfl|rfl
      · exact link hk (by simp) (bar bi) (bar di')
      · exact link hk (by simp) (bar ei) (by simp)
    · rcases rl t htH hp with rfl|rfl
      · exact link hl (by simp) (bar ci) (bar ei)
      · exact link hl (by simp) (bar di') (by simp)
  exact r.exhaust af (T := {a,d,e}) (Finset.card_eq_three.mpr ⟨a,d,e,ad,ae,de,rfl⟩)
    (by simp) (fun t ht => (row t ht).1) hh his (fun t ht => (row t ht).2)


/-- At least two of the four unavailable marked points share an edge. -/
theorem Residue.adjacent (r : Residue H I M) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ p, ({i,j,p} : Finset α) ∈ H := by
  by_contra hn
  apply r.nonsep ⟨r.allowed.inA.1,r.allowed.subcubic,r.low,?_⟩
  intro i hi j hj ij hadj
  obtain ⟨_,e,he,hie,hje⟩ := adj_iff_incident.mp hadj
  obtain ⟨p,-,-,rfl⟩ := exists_third r.allowed.inA.1 he hie hje ij
  exact hn ⟨i,hi,j,hj,p,he⟩

end PA757.Four
