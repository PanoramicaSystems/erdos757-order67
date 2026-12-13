module

public import ArrowRows

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12.
The forced degrees in the seven-edge configuration.
-/

@[expose] public section

open E757
namespace PA757.SevenShape

variable {α : Type*} [DecidableEq α] {H : System α}
    {u v w x b y z s t l : α} {M L : ℕ}

structure Separated (A B C D E F G : Finset α) : Prop where
  nAB : A ≠ B
  nAC : A ≠ C
  nAD : A ≠ D
  nAE : A ≠ E
  nAF : A ≠ F
  nAG : A ≠ G
  nBC : B ≠ C
  nBD : B ≠ D
  nBE : B ≠ E
  nBF : B ≠ F
  nBG : B ≠ G
  nCD : C ≠ D
  nCE : C ≠ E
  nCF : C ≠ F
  nCG : C ≠ G
  nDE : D ≠ E
  nDF : D ≠ F
  nDG : D ≠ G
  nEF : E ≠ F
  nEG : E ≠ G
  nFG : F ≠ G

theorem separate (h : SevenShape H u v w x b y z s l t) (ha : Allowed H)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) (svw : SepLeaves H v w) :
    Separated {u,x,b} {v,y,z} {w,s,l} {x,y,s} {x,z,t} {b,s,t} {y,l,t} := by
  let A : Finset α := {u,x,b}
  let B : Finset α := {v,y,z}
  let C : Finset α := {w,s,l}
  let D : Finset α := {x,y,s}
  let E : Finset α := {x,z,t}
  let F : Finset α := {b,s,t}
  let G : Finset α := {y,l,t}
  have huv := suv _ h.left (by simp) _ h.middle (by simp)
  have huw := suw _ h.left (by simp) _ h.right (by simp)
  have hvw := svw _ h.middle (by simp) _ h.right (by simp)
  obtain ⟨htA,htB,htC⟩ := h.spare ha suv suw
  have htD : t ∉ D := by
    have hx : t ≠ x := fun hv => htA (by simp [hv])
    have hy : t ≠ y := fun hv => htB (by simp [hv])
    have hs : t ≠ s := fun hv => htC (by simp [hv])
    simp [D,hx,hy,hs]
  have hyA : y ∉ A := Finset.disjoint_right.mp huv (by simp)
  have hxB : x ∉ B := Finset.disjoint_left.mp huv (by simp)
  have hxC : x ∉ C := Finset.disjoint_left.mp huw (by simp)
  have hyC : y ∉ C := Finset.disjoint_left.mp hvw (by simp)
  have hxF : x ∉ F := by
    have hxb := (triple_ne ha.inA.1 h.left).2.2
    have hxs := (triple_ne ha.inA.1 h.core).2.1
    have hxt := (triple_ne ha.inA.1 h.xy).2.1
    simp [F,hxb,hxs,hxt]
  have hxG : x ∉ G := by
    have hxy := (triple_ne ha.inA.1 h.core).1
    have hxl : x ≠ l := fun hh => hxC (by simp [C,hh])
    have hxt := (triple_ne ha.inA.1 h.xy).2.1
    simp [G,hxy,hxl,hxt]
  have hbG : b ∉ G := by
    have hby : b ≠ y := fun hh => hyA (by rw [← hh]; simp [A])
    have hbl : b ≠ l := fun hh => Finset.disjoint_left.mp huw
      (show b ∈ _ by simp) (by simp [hh])
    have hbt := (triple_ne ha.inA.1 h.xs).2.1
    simp [G,hby,hbl,hbt]
  have nAB : A ≠ B := row_ne hyA (by simp [B])
  have nAC : A ≠ C := row_ne' (by simp [A]) hxC
  have nAD : A ≠ D := row_ne hyA (by simp [D])
  have nAE : A ≠ E := row_ne htA (by simp [E])
  have nAF : A ≠ F := row_ne htA (by simp [F])
  have nAG : A ≠ G := row_ne htA (by simp [G])
  have nBC : B ≠ C := row_ne' (by simp [B]) hyC
  have nBD : B ≠ D := row_ne hxB (by simp [D])
  have nBE : B ≠ E := row_ne htB (by simp [E])
  have nBF : B ≠ F := row_ne htB (by simp [F])
  have nBG : B ≠ G := row_ne htB (by simp [G])
  have nCD : C ≠ D := row_ne hxC (by simp [D])
  have nCE : C ≠ E := row_ne htC (by simp [E])
  have nCF : C ≠ F := row_ne htC (by simp [F])
  have nCG : C ≠ G := row_ne htC (by simp [G])
  have nDE : D ≠ E := row_ne htD (by simp [E])
  have nDF : D ≠ F := row_ne htD (by simp [F])
  have nDG : D ≠ G := row_ne htD (by simp [G])
  have nEF : E ≠ F := row_ne' (by simp [E]) hxF
  have nEG : E ≠ G := row_ne' (by simp [E]) hxG
  have nFG : F ≠ G := row_ne' (by simp [F]) hbG
  exact ⟨nAB,nAC,nAD,nAE,nAF,nAG,nBC,
    nBD,nBE,nBF,nBG,nCD,nCE,nCF,
    nCG,nDE,nDF,nDG,nEF,nEG,nFG⟩

theorem incidence {J : System α} (hsub : rows u v w x b y z s l t ⊆ J)
    (h : SevenShape H u v w x b y z s l t) (ha : Allowed H)
    (du : deg H u = 1) (dv : deg H v = 1) (dw : deg H w = 1)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) (svw : SepLeaves H v w) :
    (rows u v w x b y z s l t).card = 7 ∧ (∀ a ∈ ({u,x,v,y,w,s,t} : Finset α), deg H a ≤ deg J a) ∧
      (∀ a ∈ ({b,z,l} : Finset α), 2 ≤ deg J a) := by
  let A : Finset α := {u,x,b}
  let B : Finset α := {v,y,z}
  let C : Finset α := {w,s,l}
  let D : Finset α := {x,y,s}
  let E : Finset α := {x,z,t}
  let F : Finset α := {b,s,t}
  let G : Finset α := {y,l,t}
  have mA : A ∈ J := hsub (by simp [rows,A])
  have mB : B ∈ J := hsub (by simp [rows,B])
  have mC : C ∈ J := hsub (by simp [rows,C])
  have mD : D ∈ J := hsub (by simp [rows,D])
  have mE : E ∈ J := hsub (by simp [rows,E])
  have mF : F ∈ J := hsub (by simp [rows,F])
  have mG : G ∈ J := hsub (by simp [rows,G])
  obtain ⟨nAB,nAC,nAD,nAE,nAF,nAG,nBC,
    nBD,nBE,nBF,nBG,nCD,nCE,nCF,
    nCG,nDE,nDF,nDG,nEF,nEG,nFG⟩ := h.separate ha suv suw svw
  refine ⟨card_seven nAB nAC nAD nAE nAF nAG nBC nBD nBE nBF nBG nCD nCE nCF nCG
    nDE nDF nDG nEF nEG nFG,?_,?_⟩
  · intro a ha'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact du.le.trans (one_le_deg (mem_verts_of_mem mA (by simp [A])))
    · exact (ha.subcubic _).trans (three_le_deg mA mD mE (by simp [A])
        (by simp [D]) (by simp [E]) nAD nAE nDE)
    · exact dv.le.trans (one_le_deg (mem_verts_of_mem mB (by simp [B])))
    · exact (ha.subcubic _).trans (three_le_deg mB mD mG (by simp [B])
        (by simp [D]) (by simp [G]) nBD nBG nDG)
    · exact dw.le.trans (one_le_deg (mem_verts_of_mem mC (by simp [C])))
    · exact (ha.subcubic _).trans (three_le_deg mC mD mF (by simp [C])
        (by simp [D]) (by simp [F]) nCD nCF nDF)
    · exact (ha.subcubic _).trans (three_le_deg mE mF mG (by simp [E])
        (by simp [F]) (by simp [G]) nEF nEG nFG)
  · intro a ha'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl|rfl|rfl
    · exact two_le_deg mA mF (by simp [A]) (by simp [F]) nAF
    · exact two_le_deg mB mE (by simp [B]) (by simp [E]) nBE
    · exact two_le_deg mC mG (by simp [C]) (by simp [G]) nCG

theorem impossible (h : SevenShape H u v w x b y z s l t)
    (hl : Low α M L) (he : Earlier α M) (ha : Allowed H) (hc : CutFree H)
    (hm : H.card ≤ M) (hn : H.card ≤ L) (hu : U H ≤ 5)
    (du : deg H u = 1) (dv : deg H v = 1) (dw : deg H w = 1)
    (suv : SepLeaves H u v) (suw : SepLeaves H u w) (svw : SepLeaves H v w) : False := by
  obtain ⟨hj,hd,hb⟩ := h.incidence (Finset.Subset.refl _) ha du dv dw suv suw svw
  apply hl.seven_budget he ha hc hm hn hu h.rows_sub hj (rows_cover u v w x b y z s l t)
    _ (h.internal_card ha suv suw svw).ge h.internal_sub hd _ (rows_points u v w x b y z s l t) hb
  · have := Finset.card_insert_le x ({y,s} : Finset α)
    have h' := Finset.card_insert_le y ({s} : Finset α)
    rw [Finset.card_singleton] at h'
    omega
  · have := Finset.card_insert_le b ({z,l} : Finset α)
    have h' := Finset.card_insert_le z ({l} : Finset α)
    rw [Finset.card_singleton] at h'
    omega

end PA757.SevenShape
