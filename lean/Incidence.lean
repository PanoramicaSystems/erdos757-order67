import Fresh
/- Pair deletions, supports and degree deficits for High §§1,3,5.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757
namespace PA757.Review
variable {H K : System ℝ} {x y z p : ℝ} {e f : Finset ℝ}
theorem Admissible.nn (a : Admissible H) : 0 ≤ slack H := slack_nonneg a.ha a.hs
theorem one_loss (a : Admissible H) (hx : x ∈ verts H) :
    slack (del H {x}) + 2*(deg H x : ℤ) + 3*(isolates H {x}).card ≤ slack H + 8 := by
  have hv := card_verts_eq_del (Finset.singleton_subset_iff.mpr hx)
  rw [Finset.card_singleton] at hv
  have hm := card_eq_card_del_add_deg H x
  have ht := tau_le_tau_del_add_one a.ha.edges_nonempty x
  unfold slack
  omega

theorem two_loss (a : Admissible H) (hx : x ∈ verts H) (hy : y ∈ verts H)
    (hne : x ≠ y) (hi : Incomp H x y) :
    slack (del H {x,y}) + 2*((H \ del H {x,y}).card : ℤ) +
    3*(isolates H {x,y}).card ≤ slack H + 5 := by
  have sub := del_subset H {x,y}
  have ht := incomp_del_le a.ha hne hi
  have hv := card_verts_eq_del (show ({x,y} : Finset ℝ) ⊆ verts H from Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩)
  rw [Finset.card_pair hne] at hv
  have hm := Finset.card_sdiff_add_card_eq_card sub
  unfold slack
  omega

theorem single_slack (ha : InA H) (h : H = {e}) : slack H = 0 := by
  have he : e ∈ H := by simp [h]
  have hc := ha.1.card3 e he
  unfold slack
  rw [h,verts_singleton,Finset.card_singleton,tau_singleton hc,hc]
  norm_num

theorem not_single (ha : InA H) (hb : slack H = 1) : 1 < H.card := by
  by_contra! hh
  rcases H.eq_empty_or_nonempty with h|h
  · unfold slack at hb
    rw [h,tau_empty,Finset.card_empty] at hb
    omega
  have h1 := Finset.card_pos.mpr h
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show H.card = 1 by omega)
  have := single_slack ha he
  omega

theorem corner_lower (a : Admissible H) (cf : CutFree H) (hm : 1 < H.card)
    (dx : deg H x = 1) (he : e ∈ H) (hx : x ∈ e) (hy : y ∈ e) (hne : x ≠ y) :
    2 ≤ deg H y := by
  have d := one_le_deg (mem_verts_of_mem he hy)
  by_contra h
  have hh := cf.double_leaf a.ha he hx hy hne dx (by omega)
  rw [hh,Finset.card_singleton] at hm
  omega

theorem supports_disjoint (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) (he : e ∈ H) (hf : f ∈ H) (hx : x ∈ e) (hy : y ∈ f)
    (dx : deg H x = 1) (dy : deg H y = 1) (hne : x ≠ y) : Disjoint e f := by
  have cf := cut_free a.ha a.hs hb c
  have hef : e ≠ f := by
    intro heq
    have := corner_lower a cf hm dx he hx (heq.symm ▸ hy) hne
    omega
  apply Finset.disjoint_left.mpr
  intro z hze hzf
  have d := two_le_deg he hf hze hzf hef
  have xz : x ≠ z := by intro h; rw [h] at dx; omega
  have yz : y ≠ z := by intro h; rw [h] at dy; omega
  have iz : ({x,y} : Finset ℝ) ⊆ isolates H {z} :=
    Finset.insert_subset_iff.mpr ⟨leaf_isolated dx he hx hze xz,
      Finset.singleton_subset_iff.mpr (leaf_isolated dy hf hy hzf yz)⟩
  have il := Finset.card_le_card iz
  rw [Finset.card_pair hne] at il
  have nn := (a.sub (del_subset H {z})).nn
  have := one_loss a (mem_verts_of_mem he hze)
  omega

noncomputable def leaves (H : System ℝ) := (verts H).filter (fun x => deg H x = 1)
def CleanAt (H : System ℝ) (x : ℝ) : Prop :=
  deg H x = 1 ∧ ∀ y, (adjGraph H).Adj x y → deg H y = 2
open scoped Classical in
noncomputable def clean (H : System ℝ) := (verts H).filter (CleanAt H)

theorem clean_sub : clean H ⊆ leaves H := by
  classical
  intro z hz
  obtain ⟨hz,d⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,d.1⟩

theorem clean_hereditary (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) (hs : H ⊆ K) (hx : x ∈ verts H) (hc : x ∈ clean K) :
    x ∈ clean H := by
  classical
  have hh := (Finset.mem_filter.mp hc).2
  have dx : deg H x = 1 := by
    have := deg_mono hs x
    have := one_le_deg hx
    have := hh.1
    omega
  refine Finset.mem_filter.mpr ⟨hx,dx,?_⟩
  intro y hy
  obtain ⟨hne,e,he,hxe,hye⟩ := adj_iff_incident.mp hy
  have dy := corner_lower a (cut_free a.ha a.hs hb c) hm dx he hxe hye hne
  have dy' := hh.2 y (adj_iff_incident.mpr ⟨hne,e,hs he,hxe,hye⟩)
  have := deg_mono hs y
  omega

theorem supports (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) : ∃ f : ℝ → Finset ℝ,
    (∀ x ∈ leaves H, f x ∈ H ∧ x ∈ f x) ∧
    (↑(leaves H) : Set ℝ).PairwiseDisjoint f := by
  classical
  have h : ∀ x ∈ leaves H, ∃ e ∈ H, x ∈ e :=
    fun _ hx => in_verts_iff.mp (Finset.mem_filter.mp hx).1
  choose! f hf hmem using h
  refine ⟨f,fun x hx => ⟨hf x hx,hmem x hx⟩,?_⟩
  intro x hx y hy hne
  exact supports_disjoint a c hb hm (hf x hx) (hf y hy) (hmem x hx) (hmem y hy)
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hne

theorem leaf_count (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) : 3*(leaves H).card ≤ (verts H).card := by
  obtain ⟨f,hf,dis⟩ := supports a c hb hm
  have sub : (leaves H).biUnion f ⊆ verts H := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    exact mem_verts_of_mem (hf x hx).1 hz
  have h := Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Finset.sum_congr rfl
    (show ∀ x ∈ leaves H, (f x).card = 3 from fun x hx => a.ha.1.card3 _ (hf x hx).1),
    Finset.sum_const,smul_eq_mul] at h
  omega

theorem leaf_deficit (a : Admissible H) :
    2*(verts H).card ≤ 3*H.card + (leaves H).card := by
  have h : ∑ _x ∈ verts H, (2:ℕ) ≤
      ∑ x ∈ verts H, (deg H x + if deg H x = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x hx
    have := one_le_deg hx
    split <;> omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,sum_deg_eq a.ha.1,
    ← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at h
  unfold leaves
  omega

theorem clean_deficit (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) (d : Subcubic H) :
    4*(clean H).card + 3*H.card ≤ 3*(verts H).card := by
  classical
  obtain ⟨f,hf,dis⟩ := supports a c hb hm
  have sub : (clean H).biUnion f ⊆ verts H := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    exact mem_verts_of_mem (hf x (clean_sub hx)).1 hz
  have dp : (↑(clean H) : Set ℝ).PairwiseDisjoint f := fun _ hx _ hy hne =>
    dis (clean_sub hx) (clean_sub hy) hne
  let r := fun x => 3-deg H x
  have sum : (∑ z ∈ verts H, r z) + 3*H.card = 3*(verts H).card := by
    have h := Finset.sum_congr (Finset.Subset.antisymm
      (Finset.Subset.refl (verts H)) (Finset.Subset.refl _))
      (show ∀ x ∈ verts H, r x + deg H x = 3 by intro x _; dsimp [r]; have := d x; omega)
    rw [Finset.sum_add_distrib,sum_deg_eq a.ha.1,Finset.sum_const,smul_eq_mul] at h
    omega
  have hle : (∑ _x ∈ clean H, (4:ℕ)) ≤ ∑ z ∈ (clean H).biUnion f, r z := by
    rw [Finset.sum_biUnion dp]
    apply Finset.sum_le_sum
    intro x hx
    have hclean := (Finset.mem_filter.mp hx).2
    obtain ⟨he,hx'⟩ := hf x (clean_sub hx)
    have h1 := Finset.sum_erase_add (f x) r hx'
    have h2 : (∑ _z ∈ (f x).erase x, (1:ℕ)) ≤ ∑ z ∈ (f x).erase x, r z := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
      have := hclean.2 z (adj_iff_incident.mpr ⟨hn.symm,_,he,hx',hz⟩)
      dsimp [r]
      omega
    rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx',a.ha.1.card3 _ he] at h2
    have hr : r x = 2 := by simp [r,hclean.1]
    omega
  rw [Finset.sum_const,smul_eq_mul] at hle
  have h := Finset.sum_le_sum_of_subset sub (f := r)
  omega

theorem incompatible_nonleaves (a : Admissible H) (hb : slack H ≤ 1)
    (hx : 2 ≤ deg H x) (hy : 2 ≤ deg H y) (hi : Incomp H x y) :
    slack H = 1 ∧ deg H x = 2 ∧ deg H y = 2 ∧ (adjGraph H).Adj x y ∧
    (H \ del H {x,y}).card = 3 ∧ isolates H {x,y} = ∅ ∧
    slack (del H {x,y}) = 0 ∧ tau (del H {x,y}) + 1 = tau H := by
  have hx' := mem_verts_of_deg_pos (show 0 < deg H x by omega)
  have hy' := mem_verts_of_deg_pos (show 0 < deg H y by omega)
  have hn := (available a.ha a.hs (by omega) hx').ne_of_incomp hi
  have b := two_loss a hx' hy' hn hi
  have nn := (a.sub (del_subset H {x,y})).nn
  have e := pair_loss_le a.ha hn
  have adj : (adjGraph H).Adj x y := by
    by_contra h
    have := pair_loss_nonadj h hn
    omega
  refine ⟨by omega,by omega,by omega,adj,by omega,Finset.card_eq_zero.mp (by omega),by omega,?_⟩
  have hv := card_verts_eq_del (show ({x,y} : Finset ℝ) ⊆ verts H from Finset.insert_subset_iff.mpr ⟨hx',Finset.singleton_subset_iff.mpr hy'⟩)
  rw [Finset.card_pair hn] at hv
  have hm := Finset.card_sdiff_add_card_eq_card (del_subset H {x,y})
  have ht := incomp_del_le a.ha hn hi
  unfold slack at hb nn
  omega

theorem leaf_pair_adj (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (dx : deg H x = 1) (dy : deg H y = 1) (hi : Incomp H x y)
    (ht : PairTool H) : (adjGraph H).Adj x y := by
  have hx := mem_verts_of_deg_pos (show 0 < deg H x by omega)
  have hy := mem_verts_of_deg_pos (show 0 < deg H y by omega)
  have xy := (available a.ha a.hs (by omega) hx).ne_of_incomp hi
  obtain ⟨e,he,hxe⟩ := in_verts_iff.mp hx
  obtain ⟨f,hf,hyf⟩ := in_verts_iff.mp hy
  by_contra hn
  have hne : e ≠ f := by
    intro h; exact hn (adj_iff_incident.mpr ⟨xy,e,he,hxe,h.symm ▸ hyf⟩)
  have hm : 1 < H.card := by
    have h := Finset.card_le_card
      (show ({e,f} : System ℝ) ⊆ H from Finset.insert_subset_iff.mpr ⟨he,Finset.singleton_subset_iff.mpr hf⟩)
    rw [Finset.card_pair hne] at h
    omega
  have ds := supports_disjoint a c hb hm he hf hxe hyf dx dy xy
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (e.erase x).card by
    rw [Finset.card_erase_of_mem hxe,a.ha.1.card3 _ he]; omega)
  obtain ⟨zx,hze⟩ := Finset.mem_erase.mp hz
  have hzf := Finset.disjoint_left.mp ds hze
  have zy : z ≠ y := fun eq => hzf (eq.symm ▸ hyf)
  have hnadj : ¬ (adjGraph H).Adj z y := by
    intro h
    obtain ⟨_,g,hg,hzg,hyg⟩ := adj_iff_incident.mp h
    exact hzf (leaf_only dy hf hyf hg hyg ▸ hzg)
  exact ht x hx z (mem_verts_of_mem he hze) y hy zy hnadj
    (leaf_incomp dx he hxe hze zx.symm) hi

theorem tight_inc (a : Admissible H) (c : Connected H) (hb : slack H = 0)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hi : Incomp H x y) :
    (adjGraph H).Adj x y ∧ (deg H x = 1 ∨ deg H y = 1) := by
  have dx := one_le_deg hx
  have dy := one_le_deg hy
  have hne := (available a.ha a.hs (by omega) hx).ne_of_incomp hi
  have b := two_loss a hx hy hne hi
  have nn := (a.sub (del_subset H {x,y})).nn
  have h := pair_loss_le a.ha hne
  refine ⟨?_,by omega⟩
  by_contra hn
  have := pair_loss_nonadj hn hne
  exact hn (leaf_pair_adj a c (by omega) (by omega) (by omega) hi (tool_tight a c hb))

#print axioms clean_deficit
#print axioms tight_inc
#print axioms incompatible_nonleaves

/-- In fact the obstruction graph has no branching at nonleaves. -/
theorem two_bad_leaf (a : Admissible H) (hb : slack H ≤ 1) (hx : x ∈ verts H)
    (hy : y ∈ verts H) (hz : z ∈ verts H) (hne : y ≠ z)
    (iy : Incomp H x y) (iz : Incomp H x z) : deg H x = 1 := by
  have av := available a.ha a.hs (by omega) hx
  have hv := one_le_deg hx
  have hn := av.ne_of_incomp iy
  have hn' := av.ne_of_incomp iz
  have k := a.sub (del_subset H {x})
  have nn := k.nn
  have h := one_loss a hx
  have uy := av.forces_absence a.ha iy
  have uz := av.forces_absence a.ha iz
  by_contra hd
  by_cases hyv : y ∈ verts (del H {x})
  · by_cases hzv : z ∈ verts (del H {x})
    · have := two_unavailable k.ha k.hs hyv hzv hne uy uz
      omega
    · have hi : z ∈ isolates H {x} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,hzv⟩,by simpa using hn'.symm⟩
      have hpos := Finset.card_pos.mpr (show (isolates H {x}).Nonempty from ⟨_,hi⟩)
      exact uy (available k.ha k.hs (by omega) hyv)
  · have hi : y ∈ isolates H {x} :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hy,hyv⟩,by simpa using hn.symm⟩
    have hpos := Finset.card_pos.mpr (show (isolates H {x}).Nonempty from ⟨_,hi⟩)
    by_cases hzv : z ∈ verts (del H {x})
    · exact uz (available k.ha k.hs (by omega) hzv)
    have hi' : z ∈ isolates H {x} :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,hzv⟩,by simpa using hn'.symm⟩
    exact hne ((Finset.card_le_one.mp (show (isolates H {x}).card ≤ 1 by omega)) y hi z hi')

theorem no_bad_leaves (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) (ht : PairTool H) (dx : deg H x = 1) (dy : deg H y = 1)
    (hi : Incomp H x y) : False := by
  obtain ⟨hne,e,he,hxe,hye⟩ := adj_iff_incident.mp (leaf_pair_adj a c hb dx dy hi ht)
  have := corner_lower a (cut_free a.ha a.hs hb c) hm dx he hxe hye hne
  omega

theorem star_forest (a : Admissible H) (c : Connected H) (hb : slack H ≤ 1)
    (hm : 1 < H.card) (ht : PairTool H)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hz : z ∈ verts H) (hp : p ∈ verts H)
    (hz' : y ≠ z) (hp' : x ≠ p) (hxy : Incomp H x y)
    (hxz : Incomp H x z) (hyp : Incomp H y p) : False :=
  no_bad_leaves a c hb hm ht (two_bad_leaf a hb hx hy hz hz' hxy hxz)
    (two_bad_leaf a hb hy hx hp hp' hxy.symm hyp) hxy

theorem positive_no_triangle (ht : TightLeafInput) (a : Admissible H) (c : Connected H)
    (hb : slack H = 1) (hs : (verts H).card ≤ 65)
    (hx : x ∈ verts H) (hy : y ∈ verts H) (hz : z ∈ verts H)
    (hxy : Incomp H x y) (hxz : Incomp H x z) (hyz : Incomp H y z) : False := by
  have xy := (available a.ha a.hs (by omega) hx).ne_of_incomp hxy
  have xz := (available a.ha a.hs (by omega) hx).ne_of_incomp hxz
  have yz := (available a.ha a.hs (by omega) hy).ne_of_incomp hyz
  have hm := not_single a.ha hb
  by_cases h8 : (verts H).card = 8
  · have l := leaf_count a c hb.le hm
    have dx := two_bad_leaf a hb.le hx hy hz yz hxy hxz
    have dy := two_bad_leaf a hb.le hy hx hz xz hxy.symm hyz
    have dz := two_bad_leaf a hb.le hz hx hy xy hxz.symm hyz.symm
    have sub : ({x,y,z} : Finset ℝ) ⊆ leaves H := by
      simp [Finset.insert_subset_iff,leaves,hx,hy,hz,dx,dy,dz]
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp [xy,xz]), Finset.card_pair yz] at h
    omega
  exact star_forest a c hb.le hm (tool_positive ht a c hb hs h8) hx hy hz hz yz xz hxy hxz hyz

#print axioms star_forest
#print axioms positive_no_triangle
end PA757.Review
