import Bare17
/- The elementary tight possibilities through 17, independent of No21Input or the small contact conclusions.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

def little (n m : ℕ) :=
  (n = 3 ∧ m = 1) ∨ (n = 10 ∧ m = 7) ∨ (n = 14 ∧ m = 12) ∨ (n = 17 ∧ m = 13)

theorem little_numbers {n m t : ℕ} (s : m + 2 ≤ n)
    (h : 2*(n : ℤ) - 2*m - 1 ≤ n) (b : 3*(n:ℤ)+2*m-11*t = 0) (l : n ≤ 17) :
    little n m ∨ (n = 13 ∧ m = 8) ∨ (n = 16 ∧ m = 9) := by
  unfold little
  have ht : 0 ≤ t ∧ t ≤ 7 := by omega
  have aux : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases aux with h|h|h|h|h|h|h|h <;> omega

theorem little_tight (a : Admissible H) (hc : Connected H) (b : slack H = 0)
    (size : (verts H).card ≤ 17) : little (verts H).card H.card := by
  suffices enough : ∀ n, ∀ K : sys, (verts K).card = n → Admissible K → Connected K →
      slack K = 0 → n ≤ 17 → little n K.card from enough _ H rfl a hc b size
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hn a c b s
    subst n
    have cnt := sparse_count a.ha a.hs c.1
    have alt := little_numbers (t:=tau K) (by omega : K.card + 2 ≤ (verts K).card)
      (connected_size a c (by omega)) b s
    by_contra no
    have bad := alt.resolve_left no
    have high : ¬ Subcubic K := by
      intro d
      have := u_bound a c d (by omega)
      omega
    obtain ⟨x,dx⟩ := high_of_not_subcubic a (by omega) high
    let F := del K {x}
    have h := raised a (by omega) dx
    have eq : touched F (linkDemands K F) = comps F :=
      Finset.Subset.antisymm touch_sub (connected_meeting_links c
        (del_strict (mem_verts_of_deg_pos (by omega))))
    have cap := h.s.size_le
    have nz := h.s.touched_ne.card_pos
    change (touched F (linkDemands K F)).card ≤ 3 at cap
    rw [eq] at cap nz
    have nn : (verts F).card + 1 = (verts K).card := h.order
    have mm : F.card + 4 = K.card := h.count
    have each : ∀ A ∈ comps F, little (verts A).card A.card := by
      intro A ha
      have sub := (isClosedIn_of_mem_comps ha).1
      have := Finset.card_le_card (verts_mono sub)
      exact ih _ (by omega) A rfl (h.s.adm.sub sub) (connected_component h.s.adm.ha ha)
        (component_tight h.s.adm (h.b.trans b) ha) (by omega)
    have hn := sum_card_verts_comps (a.ha.mono (del_subset K {x})).edges_nonempty
    have hm := sum_card_comps (a.ha.mono (del_subset K {x})).edges_nonempty
    change ∑ C ∈ comps F, (verts C).card = (verts F).card at hn
    change ∑ C ∈ comps F, C.card = F.card at hm
    unfold little at each
    by_cases three : (comps F).card = 3
    · obtain ⟨X,Y,Z,xy,xz,yz,rfl'⟩ := Finset.card_eq_three.mp three
      rw [rfl',sum_tri _ xy xz yz] at hn hm
      have := each X (by rw [rfl'];simp)
      have := each Y (by rw [rfl'];simp)
      have := each Z (by rw [rfl'];simp)
      omega
    by_cases two : (comps F).card = 2
    · obtain ⟨X,Y,xy,eq'⟩ := Finset.card_eq_two.mp two
      rw [eq',Finset.sum_pair xy] at hn hm
      have := each X (by rw [eq'];simp)
      have := each Y (by rw [eq'];simp)
      omega
    obtain ⟨X,eq'⟩ := Finset.card_eq_one.mp (show (comps F).card = 1 by omega)
    rw [eq',Finset.sum_singleton] at hn hm
    have := each X (by rw [eq'];simp)
    omega

#print axioms little_tight
end PA757.Review.Tables
