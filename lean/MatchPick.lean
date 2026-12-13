import TenStart
/- A kernel-executable list of disjoint link choices. Every ordering of the old vertices works.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def apart (e r : Row) := e.all fun i => !(r.contains i)

def starts : Grid → List (Row × Grid)
  | [] => []
  | e :: G => (e, G.filter (apart e)) :: starts G

def choices : ℕ → Grid → List Grid
  | 0, _ => [[]]
  | d+1, G => (starts G).flatMap fun (e,F) => (choices d F).map (e :: ·)

def cone (n : ℕ) (G : Grid) := G.map (n :: ·)

theorem cone_mem : u ∈ build f (cone n G) ↔ ∃ e ∈ G, insert (f n) (put f e) = u := by
  simp [cone]

theorem find_start (P : Row → Prop) (hit : ∃ e ∈ G, P e) :
    ∃ e F, (e,F) ∈ starts G ∧ P e ∧
      ((∀ r ∈ G, P r → r ≠ e → apart e r → r ∈ F) ∧ e ∈ G ∧ ∀ w ∈ F, w ∈ G) := by
  induction G with
  | nil => simp at hit
  | cons e G ih =>
    by_cases h : P e
    · refine ⟨e,G.filter (apart e),by simp [starts],h,?_,by simp,?_⟩
      · intro r hr _ ne hd
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp hr).resolve_left ne,hd⟩
      intro w hw
      exact List.mem_cons_of_mem _ (List.mem_filter.mp hw).1
    obtain ⟨r,F,hr,q,go,es,fs⟩ := ih (by simpa [h] using hit)
    exact ⟨_,_,List.mem_cons_of_mem _ hr,q,fun w hw pw => go w ((List.mem_cons.mp hw).resolve_left
      (fun eq => h (eq ▸ pw))) pw,List.mem_cons_of_mem _ es,fun w hw => List.mem_cons_of_mem _ (fs w hw)⟩

theorem choices_full (lin : InA K) (sub : K ⊆ build f (cone n G))
    (miss : ∀ i < n, f i ≠ f n) (sm : bounded n G) (num : K.card = m) :
    ∃ L ∈ choices m G, K = build f (cone n L) := by
  induction m generalizing K G with
  | zero =>
    rw [Finset.card_eq_zero.mp num]
    exact ⟨[],by simp [choices],rfl⟩
  | succ m ih =>
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
    obtain ⟨w,hw,eq⟩ := cone_mem.mp (sub hv)
    let P := fun e => insert (f n) (put f e) ∈ K
    obtain ⟨e,F,hst,pe,go,es,fs⟩ := find_start P (G:=G) (by
      exact ⟨w,hw,by unfold P;rw [eq];exact hv⟩)
    let u := insert (f n) (put f e)
    have hu : u ∈ K := pe
    have next : K.erase u ⊆ build f (cone n F) := by
      intro v hv
      obtain ⟨ne,hv⟩ := Finset.mem_erase.mp hv
      obtain ⟨r,hr,eq⟩ := cone_mem.mp (sub hv)
      refine cone_mem.mpr ⟨r,go r hr (by unfold P;rw [eq];exact hv) (fun h => ne (by rw [← eq,h])) ?_,eq⟩
      apply List.all_eq_true.mpr
      intro i hi
      simp only [Bool.not_eq_true',Bool.eq_false_iff]
      intro ir
      apply ne
      exact eq_of_two_common lin.1 hv hu (miss i (within sm es hi))
        (by rw [← eq];exact Finset.mem_insert_of_mem (put_mem.mpr ⟨i,List.contains_iff_mem.mp ir,rfl⟩))
        (by rw [← eq];simp)
        (Finset.mem_insert_of_mem (put_mem.mpr ⟨i,hi,rfl⟩)) (Finset.mem_insert_self _ _)
    have sf : bounded n F := List.all_eq_true.mpr (fun _ h => List.all_eq_true.mp sm _ (fs _ h))
    obtain ⟨L,hl,same⟩ := ih (lin.mono (Finset.erase_subset u K)) next sf
      (by have := Finset.card_erase_add_one hu; omega)
    refine ⟨e::L,List.mem_flatMap.mpr ⟨(e,F),hst,List.mem_map.mpr ⟨L,hl,rfl⟩⟩,?_⟩
    change K = build f ((n::e)::cone n L)
    rw [build_cons,put_cons,← same,Finset.insert_erase hu]

#print axioms choices_full
end PA757.Review.Tables
