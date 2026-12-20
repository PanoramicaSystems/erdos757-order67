import S1Data
import Completion

/-!
## An explicit relabelling
The only label permutations are those exhibited in the proof kit.
The injection is required precisely on the support.
-/

namespace Review757.S1
open Descent Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def send (f : ℕ → ℕ) (E : Fam) := E.image (Finset.image f)

lemma sendSupport (f : ℕ → ℕ) (E : Fam) :
    verts (send f E) = (verts E).image f := by
  ext x
  constructor
  · intro m
    obtain ⟨e,he,xe⟩ := mem_verts.mp m
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp xe
    exact Finset.mem_image.mpr ⟨i,mem_verts.mpr ⟨d,hd,hi⟩,rfl⟩
  intro m
  obtain ⟨i,mi,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨d,hd,id'⟩ := mem_verts.mp mi
  exact mem_verts.mpr ⟨d.image f,Finset.mem_image_of_mem _ hd,Finset.mem_image_of_mem _ id'⟩

def IsS1 (E : Fam) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (↑V : Set ℕ) ∧ E = send f H

def rename (g : Fin 9 → ℕ) (x h i j l : ℕ) : ℕ → ℕ
  |   0 => h
  | 106 => g 2
  | 195 => j
  | 212 => l
  | 229 => i
  | 290 => g 3
  | 390 => g 1
  | 408 => g 7
  | 454 => g 8
  | 458 => x
  | 474 => g 5
  | 490 => g 4
  | 500 => g 0
  | 526 => g 6
  | _ => 0

def mainBlock (g : Fin 9 → ℕ) (x : ℕ) :=
  insert {x,g 1,g 6} (insert {x,g 4,g 5} (Block.edges g 1))

lemma renameLeft (g : Fin 9 → ℕ) (x h i j l : ℕ) :
    send (rename g x h i j l) left.toFinset = pencil h i j l x (g 1) (g 2) := by
  simp only [send,left,List.toFinset_cons,List.toFinset_nil,Finset.image_empty,← Finset.insert_empty,
    Finset.image_insert,rename,pencil,Finset.insert_comm]

lemma renameRight (g : Fin 9 → ℕ) (x h i j l : ℕ) :
    send (rename g x h i j l) right.toFinset = mainBlock g x := by
  have row : Block.base 1 = {{1,3,4},{2,3,5},{3,6,7},{4,6,8},{5,6,0},{7,8,0}} := rfl
  simp only [send,right,List.toFinset_cons,List.toFinset_nil,Finset.image_empty,← Finset.insert_empty,
    Finset.image_insert,rename,mainBlock,Block.edges,row,
    Finset.insert_comm]

lemma of_shape (g : Fin 9 → ℕ) (x h i j l : ℕ) {E : Fam} (n : (verts E).card = 14)
    (e : E = pencil h i j l x (g 1) (g 2) ∪ mainBlock g x) : IsS1 E := by
  let f := rename g x h i j l
  have eq : E = send f H := by
    rw [separated.1,send,Finset.image_union]
    exact e.trans (congrArg₂ (· ∪ ·) (renameLeft g x h i j l).symm (renameRight g x h i j l).symm)
  refine ⟨f,?_,eq⟩
  rw [eq,sendSupport,supported] at n
  exact Finset.card_image_iff.mp (n.trans size.symm)

end Review757.S1
