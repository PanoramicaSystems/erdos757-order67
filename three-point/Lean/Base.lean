import Frame
import Low
import Attach

/-!
The four-edge pencil is the initial frame for the descent. In particular,
every point of the pencil lies on a spoke. No spoke can belong to an
intact block: the hub is exterior, and every other point of a spoke has
degree at most two.
-/

namespace Descent
open Liu757 OpenProblemsLab.HY

namespace PencilFrame

variable {h k j i x y z : ℕ} {R : Fam}

private lemma support :
    verts (pencil h k j i x y z) = insert x ({h,k,j,i} ∪ ({y,z} : Pts)) := by
  ext a
  simp [mem_verts, pencil]
  grind

private lemma spoke : ∀ a ∈ insert x ({h,k,j,i} ∪ ({y,z} : Pts)),
    ∃ e ∈ pencil h k j i x y z, h ∈ e ∧ a ∈ e := by
  simp [pencil]

private lemma priv : ∀ e ∈ pencil h k j i x y z, ¬ Disjoint e ({h,k,j,i} : Pts) := by
  simp [pencil]

private lemma apart (fresh : Disjoint {h,k,j,i} (verts R)) :
    Disjoint (pencil h k j i x y z) R := by
  refine Finset.disjoint_left.mpr fun e he heR => ?_
  obtain ⟨a,ha,hal⟩ := Finset.not_disjoint_iff.mp (priv e he)
  exact Finset.disjoint_left.mp fresh hal (subset_verts heR ha)

private lemma fullNodup (nd : [h,k,j,i,y,z].Nodup)
    (hl : x ∉ ({h,k,j,i} : Pts)) (hs : x ∉ ({y,z} : Pts)) :
    [h,k,j,i,x,y,z].Nodup := by
  simp [List.nodup_cons] at *
  grind

/-- Counts for the pencil before joining it to the rest of the family. -/
private lemma counts (nd : [h,k,j,i,x,y,z].Nodup) :
    (pencil h k j i x y z).card = 4 ∧
    deg (pencil h k j i x y z) h = 3 ∧
    (∀ a ∈ ({k,j,i} : Pts), deg (pencil h k j i x y z) a ≤ 2) ∧
    ∀ a ∈ ({x,y,z} : Pts), deg (pencil h k j i x y z) a = 1 := by
  have hc := Attach.pencil_card nd
  simp [List.nodup_cons] at nd
  obtain ⟨⟨hk,hj,hi,hx,hy,hz⟩,⟨kj,ki,kx,ky,kz⟩,⟨ji,jx,jy,jz⟩,⟨ix,iy,iz⟩,⟨xy,xz⟩,yz⟩ := nd
  refine ⟨hc,?_,?_,?_⟩
  · have he := Finset.card_filter_add_card_filter_not
      (s := pencil h k j i x y z) (fun e => h ∈ e)
    have hr : ((pencil h k j i x y z).filter (fun e => h ∉ e)).card = 1 := by
      simp [pencil,Finset.filter_insert,Finset.filter_singleton,hk,hj,hi]
    unfold deg
    omega
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · simp [deg,pencil,Finset.filter_insert,Finset.filter_singleton,Ne.symm hk,kj,ki,ky,kz]
      exact Finset.card_le_two
    · simp [deg,pencil,Finset.filter_insert,Finset.filter_singleton,Ne.symm hj,Ne.symm kj,jx,ji,jz]
      exact Finset.card_le_two
    · simp [deg,pencil,Finset.filter_insert,Finset.filter_singleton,Ne.symm hi,Ne.symm ki,
        Ne.symm ji,ix,iy]
      exact Finset.card_le_two
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · simp [deg,pencil,Finset.filter_insert,Finset.filter_singleton,Ne.symm hx,Ne.symm kx,
        Ne.symm jx,Ne.symm ix,xy,xz]
    · simp [deg,pencil,Finset.filter_insert,Finset.filter_singleton,Ne.symm hy,Ne.symm ky,
        Ne.symm jy,Ne.symm iy,Ne.symm xy,yz]
    · simp [deg,pencil,Finset.filter_insert,Finset.filter_singleton,Ne.symm hz,Ne.symm kz,
        Ne.symm jz,Ne.symm iz,Ne.symm xz,Ne.symm yz]

private lemma joined_degree (fresh : Disjoint {h,k,j,i} (verts R)) (a : ℕ) :
    deg (pencil h k j i x y z ∪ R) a = deg (pencil h k j i x y z) a + deg R a := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (apart fresh))]

private lemma degree_zero {a : ℕ} (ha : a ∉ verts R) : deg R a = 0 := by
  unfold deg
  rw [Finset.filter_eq_empty_iff.mpr (fun _ he ham => ha (subset_verts he ham)),
    Finset.card_empty]

/-- An end edge of an intact block contains a high-degree interior point. -/
private lemma end_edge {F : Fam} {t : Fin 3} {g : Fin 9 → ℕ}
    (hg : Function.Injective g) (hb : Block.edges g t ⊆ F)
    (hi : Inc F (Block.inside g) = Block.edges g t)
    {e : Pts} (he : e ∈ Block.edges g t) (hn : ¬ e ⊆ Block.inside g) :
    ∃ a ∈ e, a ∈ Block.inside g ∧ 3 ≤ deg F a := by
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i,hie,hin,hd⟩ := table_end_edge t f hf (fun hs => hn (Finset.image_subset_image hs))
  exact ⟨g i, Finset.mem_image_of_mem g hie, Finset.mem_image_of_mem g hin,
    (degree_at_interior hg hb hi hin).symm ▸ hd⟩

private lemma avoid (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i} (verts R))
    (hd : ∀ a ∈ ({x,y,z} : Pts), deg R a ≤ 1)
    (t : Fin 3) (g : Fin 9 → ℕ) (hg : Function.Injective g)
    (hb : Block.edges g t ⊆ pencil h k j i x y z ∪ R)
    (hi : Inc (pencil h k j i x y z ∪ R) (Block.inside g) = Block.edges g t) :
    Block.edges g t ⊆ R ∧ Disjoint (Block.inside g) (insert x ({h,k,j,i} ∪ ({y,z} : Pts))) := by
  obtain ⟨_,hdeg,rim,ends⟩ := counts nd
  have hnot : h ∉ verts R := Finset.disjoint_left.mp fresh (by simp)
  have hh : deg (pencil h k j i x y z ∪ R) h = 3 := by
    rw [joined_degree fresh, hdeg, degree_zero hnot]
  have low : ∀ e ∈ pencil h k j i x y z ∪ R, h ∈ e →
      ∀ a ∈ e, a ≠ h → deg (pencil h k j i x y z ∪ R) a ≤ 2 := by
    intro e he hhe a hae hne
    have he' := (Finset.mem_union.mp he).resolve_right (fun her => hnot (subset_verts her hhe))
    have hv := subset_verts he' hae
    rw [support] at hv
    have ha : a ∈ ({k,j,i} : Pts) ∨ a ∈ ({x,y,z} : Pts) := by
      simp at hv ⊢
      grind
    rw [joined_degree fresh]
    rcases ha with ha|ha
    · have hz : a ∉ verts R := Finset.disjoint_left.mp fresh (Finset.mem_insert_of_mem ha)
      rw [degree_zero hz, Nat.add_zero]
      exact rim a ha
    · rw [ends a ha]
      exact Nat.add_le_add_left (hd a ha) 1
  have hout := hub_out hg hb hi hh low
  have houtside : Disjoint (Block.inside g) (insert x ({h,k,j,i} ∪ ({y,z} : Pts))) := by
    refine Finset.disjoint_left.mpr fun a hai hav => ?_
    obtain ⟨e,he,hhe,hae⟩ := spoke a hav
    have hef := Finset.mem_union_left R he
    have heb : e ∈ Block.edges g t := by
      rw [← hi]
      exact mem_inc.mpr ⟨hef, Finset.not_disjoint_iff.mpr ⟨a,hae,hai⟩⟩
    obtain ⟨b,hbe,hbi,hd⟩ := end_edge hg hb hi heb (fun hs => hout (hs hhe))
    exact (Nat.not_succ_le_self 2) (hd.trans (low e hef hhe b hbe (fun heq => hout (heq ▸ hbi))))
  refine ⟨?_,houtside⟩
  intro e he
  apply (Finset.mem_union.mp (hb he)).resolve_left
  intro hep
  rw [← hi] at he
  obtain ⟨a,hae,hai⟩ := Finset.not_disjoint_iff.mp (mem_inc.mp he).2
  exact Finset.disjoint_left.mp houtside hai (support ▸ subset_verts hep hae)

private lemma split (nd : [h,k,j,i,x,y,z].Nodup) (fresh : Disjoint {h,k,j,i} (verts R))
    (hr : 2 ≤ R.card) (hn : ∀ a, deg (pencil h k j i x y z ∪ R) a ≠ 1) :
    Split (pencil h k j i x y z ∪ R) := by
  obtain ⟨hcard,_,_,ends⟩ := counts nd
  refine ⟨pencil h k j i x y z, Finset.subset_union_left, hcard, ?_⟩
  rw [Finset.union_sdiff_cancel_left (apart fresh), support]
  refine ⟨hr,?_⟩
  have he : insert x ({h,k,j,i} ∪ ({y,z} : Pts)) ∩ verts R = {x,y,z} := by
    ext a
    constructor
    · intro ha
      obtain ⟨hmem,hv⟩ := Finset.mem_inter.mp ha
      rcases Finset.mem_insert.mp hmem with heq|hu
      · exact Finset.mem_insert.mpr (Or.inl heq)
      exact Finset.mem_insert_of_mem ((Finset.mem_union.mp hu).resolve_left
        (fun hal => Finset.disjoint_left.mp fresh hal hv))
    · intro ha
      refine Finset.mem_inter.mpr ⟨?_,?_⟩
      · simp at ha ⊢
        grind
      · by_contra hv
        apply hn a
        rw [joined_degree fresh, ends a ha, degree_zero hv]
  rw [he]
  have hx : x ∉ ({y,z} : Pts) := by simp [List.nodup_cons] at nd; simp; grind
  have hy : y ≠ z := by simp [List.nodup_cons] at nd; grind
  rw [Finset.card_insert_of_notMem hx, Finset.card_pair hy]

end PencilFrame

open PencilFrame in
theorem pencil_frame {h k j i y z : ℕ} (nd : [h,k,j,i,y,z].Nodup) :
    Frame (fun x => pencil h k j i x y z) {h,k,j,i} {y,z} where
  sep := by
    simp [List.nodup_cons] at nd
    simp
    grind
  size := by
    have hy : y ≠ z := by simp [List.nodup_cons] at nd; grind
    rw [Finset.card_pair hy]
  vertsA _ _ _ := support
  count x hl hs := by
    have hc := (counts (fullNodup nd hl hs)).1
    simp [List.nodup_cons] at nd
    obtain ⟨⟨hk,hj,hi,_⟩,⟨kj,ki,_⟩,⟨ji,_⟩,_⟩ := nd
    simp [hc,hk,hj,hi,kj,ki,ji]
  privatePt _ _ _ := priv
  lift x w T ht := by
    simp [IsTransversal, pencil, Finset.Nonempty] at ht ⊢
    grind
  valid x hl hs R hR fresh free := by
    apply pencilQ hR (fullNodup nd hl hs) fresh
    intro he
    exact Finset.disjoint_left.mp (free _ he (by simp)) (by simp : y ∈ ({x,y,z} : Pts)) (by simp)
  avoid _ hl hs _ := PencilFrame.avoid (fullNodup nd hl hs)
  split _ hl hs _ := PencilFrame.split (fullNodup nd hl hs)

end Descent
