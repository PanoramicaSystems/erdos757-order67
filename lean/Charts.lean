import FinishOuter
/- Finite labels for the 10, 17, 21 and 22 point inputs. Repeated indices are allowed in lists.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables

abbrev Row := List ℕ
abbrev Grid := List Row
noncomputable def put (f : ℕ → ℝ) (e : Row) : link := (e.map f).toFinset
noncomputable def build (f : ℕ → ℝ) (G : Grid) : sys := (G.map (put f)).toFinset

def Model (G : Grid) (H : sys) : Prop := ∃ f, H = build f G
def bounded (n : ℕ) (G : Grid) := G.all (fun e => e.all (fun i => i < n))
def rename (p : ℕ → ℕ) (G : Grid) : Grid := G.map (List.map p)

structure Chart (H : sys) (G : Grid) (n : ℕ) (f : ℕ → ℝ) : Prop where
  eq : H = build f G
  small : bounded n G
  onto : verts H = (Finset.range n).image f
  inj : Set.InjOn f ↑(Finset.range n)

variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

@[simp] theorem put_empty : put f [] = ∅ := rfl
@[simp] theorem put_cons : put f (i :: e) = insert (f i) (put f e) := by simp [put]
@[simp] theorem put_mem : x ∈ put f e ↔ ∃ i ∈ e, f i = x := by simp [put]
@[simp] theorem put_append : put f (e ++ r) = put f e ∪ put f r := by simp [put]
@[simp] theorem build_nil : build f [] = ∅ := rfl
@[simp] theorem build_cons : build f (e :: G) = insert (put f e) (build f G) := by simp [build]
@[simp] theorem build_append : build f (G ++ L) = build f G ∪ build f L := by simp [build]
@[simp] theorem build_mem : u ∈ build f G ↔ ∃ e ∈ G, put f e = u := by simp [build]
@[simp] theorem put_map {p : ℕ → ℕ} : put f (e.map p) = put (f ∘ p) e := by simp [put]
@[simp] theorem build_rename {p : ℕ → ℕ} : build f (rename p G) = build (f ∘ p) G := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    change build f (e.map p :: rename p G) = _
    rw [build_cons,put_map,ih,build_cons]

theorem put_mono (s : ∀ i ∈ e, i ∈ r) : put f e ⊆ put f r := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := put_mem.mp hx
  exact put_mem.mpr ⟨i,s i hi,rfl⟩

theorem within (s : bounded n G) (he : e ∈ G) (hi : i ∈ e) : i < n :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp s _ he) _ hi)

theorem build_congr (s : bounded n G) (agree : ∀ i < n, f i = g i) : build f G = build g G := by
  apply congrArg List.toFinset
  apply List.map_congr_left
  intro e he
  apply congrArg List.toFinset
  exact List.map_congr_left (fun _ hi => agree _ (within s he hi))

theorem build_sub (s : bounded n G) (f : ℕ → ℝ) : verts (build f G) ⊆ (Finset.range n).image f := by
  intro x hx
  obtain ⟨u,hu,hx⟩ := in_verts_iff.mp hx
  obtain ⟨e,he,rfl⟩ := build_mem.mp hu
  obtain ⟨i,hi,rfl⟩ := put_mem.mp hx
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (within s he hi),rfl⟩

theorem chart (eq : H = build f G) (s : bounded n G) (size : n ≤ (verts H).card) :
    Chart H G n f := by
  have hv : verts H ⊆ (Finset.range n).image f := eq.symm ▸ build_sub s f
  have hc := Finset.card_image_le (s:=Finset.range n) (f:=f)
  rw [Finset.card_range] at hc
  have hh := Finset.eq_of_subset_of_card_le hv (hc.trans size)
  refine ⟨eq,s,hh,Finset.card_image_iff.mp ?_⟩
  rw [Finset.card_range]; exact le_antisymm hc (size.trans (Finset.card_le_card hv))

theorem Model.chart (h : Model G H) (s : bounded n G) (size : n ≤ (verts H).card) :
    ∃ f, Chart H G n f := by
  obtain ⟨f,eq⟩ := h
  exact ⟨f,Tables.chart eq s size⟩

namespace Chart
variable (c : Chart H G n f)
include c

theorem point (hx : x ∈ verts H) : ∃ i < n, f i = x := by
  simpa [c.onto] using hx

theorem vert (hi : i < n) : f i ∈ verts H :=
  c.onto.symm ▸ Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

theorem same (hi : i < n) (hj : j < n) (eq : f i = f j) : i = j :=
  c.inj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr hj) eq

theorem mem (hi : i < n) (he : e ∈ G) : f i ∈ put f e ↔ i ∈ e := by
  refine ⟨fun h => ?_,fun h => put_mem.mpr ⟨_,h,rfl⟩⟩
  obtain ⟨j,hj,eq⟩ := put_mem.mp h
  exact c.same (within c.small he hj) hi eq ▸ hj

theorem edge (he : e ∈ G) : put f e ∈ H := by
  rw [c.eq]
  exact build_mem.mpr ⟨_,he,rfl⟩

end Chart
#print axioms Model.chart
end PA757.Review.Tables
