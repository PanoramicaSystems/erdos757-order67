import Split
/- The effect of added incidences on eligible packings. The hypotheses
   use only points in the old system, not the new point count.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review.Psi
variable {H F K : sys} {T V e : link} {x y w z p q : ℝ} {b : ℝ → ℕ} {M : ℕ}

/-- V contains every old point on an added edge. -/
def Ports (H K : sys) (V : link) : Prop :=
  H ⊆ K ∧ ∀ e ∈ K, e ∉ H → ∀ x ∈ e, x ∈ verts H → x ∈ V

def Spared (H : sys) (V : link) (x : ℝ) := ∀ z ∈ V, ¬ Share H x z

theorem Ports.old (h : Ports H K V) (hsp : Spared H V x) (hy : Share H x y)
    (he : e ∈ K) (hye : y ∈ e) : e ∈ H :=
  Classical.byContradiction fun hn => hsp y (h.2 e he hn y hye hy.symm.mem) hy

theorem Ports.revert (h : Ports H K V) (hsp : Spared H V x) (hy : Share H x y)
    (hz : Share K y z) : Share H y z := by
  obtain ⟨e,he,hy',hz⟩ := hz
  exact ⟨e,h.old hsp hy he hy',hy',hz⟩

theorem Eligible.grow (hx : Eligible H x) (h : Ports H K V) (hs : Spared H V x) :
    Eligible K x := by
  have hh := Share.self hx.mem
  refine ⟨verts_mono h.1 hx.mem,?_,?_⟩
  · apply le_trans _ hx.low
    apply Finset.card_le_card
    intro e he
    obtain ⟨he,hxe⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨h.old hs hh he hxe,hxe⟩
  intro e he f hf ne hxe hxf a ha an b hb bn z u v
  have eh := h.old hs hh he hxe
  have fh := h.old hs hh hf hxf
  exact hx.opp e eh f fh ne hxe hxf a ha an b hb bn z
    (h.revert hs ⟨e,eh,hxe,ha⟩ u) (h.revert hs ⟨f,fh,hxf,hb⟩ v)

theorem Pack.spare (hT : Pack H T) (h : Ports H K V) :
    ∃ S, Pack K S ∧ (∀ x ∈ S, x ∈ T ∧ Spared H V x) ∧ T.card ≤ S.card + V.card := by
  classical
  let S := T.filter (Spared H V)
  have hS : ∀ x ∈ S, x ∈ T ∧ Spared H V x := fun _ h => Finset.mem_filter.mp h
  refine ⟨S,⟨fun _ hx => (hT.yes _ (hS _ hx).1).grow h (hS _ hx).2,?_⟩,hS,?_⟩
  · intro x hx y hy z hxz hyz
    obtain ⟨hx,hx'⟩ := hS x hx
    obtain ⟨hy,hy'⟩ := hS y hy
    exact hT.apart x hx y hy z (h.revert hx' (Share.self (hT.sub hx)) hxz)
      (h.revert hy' (Share.self (hT.sub hy)) hyz)
  have ex : ∀ x ∈ T \ S, ∃ z ∈ V, Share H x z := by
    intro x hx
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    by_contra! no
    exact hn (Finset.mem_filter.mpr ⟨hx,no⟩)
  choose! f hf hv using ex
  have c : (T \ S).card ≤ V.card := by
    apply Finset.card_le_card_of_injOn f (fun x hx => hf x hx)
    intro x hx y hy eq
    exact hT.apart x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
      (f x) (hv _ hx) (eq.symm ▸ hv _ hy)
  have := Finset.card_sdiff_add_card_eq_card (show S ⊆ T from Finset.filter_subset _ _)
  omega

theorem Ports.loss (h : Ports H K V) : J H ≤ J K + V.card := by
  obtain ⟨T,ht,eq⟩ := best H
  obtain ⟨S,hs,_,c⟩ := ht.spare h
  have := hs.le
  omega

theorem J_insert (H : sys) (e : link) : J H ≤ J (insert e H) + e.card :=
  Ports.loss ⟨Finset.subset_insert _ _,by
    intro f hf hn x hx _
    exact (Finset.mem_insert.mp hf).resolve_right hn ▸ hx⟩

theorem Pack.insert (h : Pack H T) (he : Eligible H x)
    (hd : ∀ y ∈ T, ∀ z, Share H x z → Share H y z → False) :
    Pack H (insert x T) := by
  constructor
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h'
    · exact he
    exact h.yes _ h'
  intro a ha c hc z u v
  rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hc with h'|hc
  · exact h'.symm
  · exact (hd _ hc z u v).elim
  · subst c; exact (hd _ ha z v u).elim
  exact h.apart _ ha _ hc z u v

theorem ports_two (hy : y ∉ verts H) (hw : w ∉ insert y (verts H)) :
    Ports H (twoEdge H z p q y w) {p,q,z} := by
  refine ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _),?_⟩
  intro e he hn u hu h
  have yn : u ≠ y := fun eq => hy (eq ▸ h)
  have wn : u ≠ w := fun eq => hw (Finset.mem_insert_of_mem (eq ▸ h))
  simp only [twoEdge,Finset.mem_insert,hn,or_false] at he
  rcases he with rfl|rfl
  · simp [yn,wn] at hu
    simp [hu]
  · simp [yn] at hu
    simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

theorem packing_two (hr : TwoEdgeResult H z p q y w) (hy : y ∉ verts H)
    (hw : w ∉ insert y (verts H)) (_hf : Fork H z p q) :
    J H ≤ J (twoEdge H z p q y w) + 2 := by
  let K := twoEdge H z p q y w
  obtain ⟨T,ht,eq⟩ := best H
  have ports : Ports H K {p,q,z} := ports_two hy hw
  obtain ⟨S,hs,inside,hc⟩ := ht.spare ports
  have card := Finset.card_insert_le p ({q,z} : link)
  have c2 := Finset.card_insert_le q ({z} : link)
  rw [Finset.card_singleton] at c2
  have h' : Pack K (insert w S) := by
    apply hs.insert (Eligible.leaf hr.leaf)
    intro x hx a u v
    obtain ⟨hxt,sp⟩ := inside x hx
    have hxa := ports.revert sp (Share.self (ht.sub hxt)) v
    have ha := hxa.symm.mem
    obtain ⟨e,he,hwe,hae⟩ := u
    have hw' : w ∉ verts H := fun h => hw (Finset.mem_insert_of_mem h)
    exact sp a (ports.2 _ he (fresh_notMem hw' hwe) _ hae ha) hxa
  have wn : w ∉ S := fun h => hw (Finset.mem_insert_of_mem (ht.sub (inside _ h).1))
  have h := h'.le
  rw [Finset.card_insert_of_notMem wn] at h
  change _ ≤ J K + 2
  omega

structure GrowResult (H : sys) (z p q y w : ℝ) : Prop extends TwoEdgeResult H z p q y w where
  fresh : y ∉ verts H
  fresh' : w ∉ insert y (verts H)
  bound : val (twoEdge H z p q y w) ≤ val H - 59
  budget : ∀ {b}, Sufficient H b → 0 < b z → 0 < b p → 0 < b q →
    ∃ b', Sufficient (twoEdge H z p q y w) b' ∧ cost (twoEdge H z p q y w) b' ≤ cost H b - 104

theorem fork_result (hf : Fork H z p q) (ha : Allowed H) (hc : Connected H) :
    ∃ y w, GrowResult H z p q y w := by
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (verts H)
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset (insert y (verts H))
  have h := hf.grow ha hc hy hw
  have hp := packing_two h hy hw hf
  have hn := congrArg Finset.card h.vertices
  rw [Finset.card_insert_of_notMem hw,Finset.card_insert_of_notMem hy] at hn
  have hb : val (twoEdge H z p q y w) ≤ val H - 59 := by
    rw [val_eq,val_eq,h.card,h.tau_eq]
    omega
  refine ⟨y,w,h,hy,hw,hb,?_⟩
  intro b s hz hp hq
  obtain ⟨b',s',ex⟩ := h.marked s hz hp hq
  rw [Excess_eq,Excess_eq,h.potential,hc.ncomp_eq_one ha.inA,
    h.connected.ncomp_eq_one h.allowed.inA] at ex
  exact ⟨b',s',by rw [cost_eq,cost_eq]; omega⟩

theorem Prior.simple (he : Prior M) (a : Allowed H) (c : CutFree H) (hm : H.card + 2 < M)
    (h : val H ≤ 58) (f : Fork H z p q) : False := by
  obtain ⟨y,w,r⟩ := fork_result f a c.connected
  have := he _ r.allowed (r.free c) (by rw [r.card]; omega)
  have := r.bound
  omega

theorem Prior.marked (he : Prior M) (a : Allowed H) (c : Connected H) (s : Sufficient H b)
    (hm : H.card + 2 < M) (h : cost H b ≤ 103)
    (hz : 0 < b z) (hp : 0 < b p) (hq : 0 < b q) (f : Fork H z p q) : False := by
  obtain ⟨y,w,r⟩ := fork_result f a c
  obtain ⟨d,hd,v⟩ := r.budget s hz hp hq
  have := he.nonneg r.allowed hd (by rw [r.card]; omega)
  omega

#print axioms fork_result
end PA757.Review.Psi
