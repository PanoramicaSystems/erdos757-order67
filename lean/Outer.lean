import Guard21
/- Interfaces for the two inductions of Subcubic §1, through the order-67 margin.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

noncomputable def S (H : sys) := Num.s (verts H).card H.card (tau H)

def Shape (H : sys) := ∃ a q : ℤ, 2 ≤ a ∧ 0 ≤ q ∧
  Num.shape (verts H).card H.card (tau H) a q

/-- A two-contact construction with two rooted tens.
    The pair is incompatible and low on the untrimmed side. -/
def Roots17 (H : sys) :=
  ∃ A B : sys, ∃ x y z : ℝ,
    A ∪ B = H ∧ Allowed A ∧ CutFree A ∧ Vector A 10 7 4 ∧
    x ∈ verts A ∧ y ∈ verts A ∧ deg A x ≤ 2 ∧ deg A y ≤ 2 ∧ Incomp A x y ∧
    z ∉ verts B ∧ Allowed (insert {x,y,z} B) ∧ CutFree (insert {x,y,z} B) ∧
    Atom (insert {x,y,z} B) ∧ deg (insert {x,y,z} B) z = 1

structure Target (H : sys) : Prop where
  pos : 0 ≤ val H
  form : Vector H 9 8 4 ∨ Shape H
  at29 : Vector H 29 23 12 → J H = 0
  at33 : Vector H 33 28 14 → 8 < val H
  at17 : Vector H 17 13 7 → Roots17 H
  at21 : Vector H 21 18 9 → ¬ Guard21

/-- Negating the full conclusion allows all structural arguments to
    retain information from cases where the proof could already stop. -/
structure Challenge (H : sys) (M : ℕ) : Prop where
  i : LocalInput
  prior : Prior M
  a : Allowed H
  c : CutFree H
  m : H.card ≤ M
  bound : M ≤ 68
  v : val H ≤ 17
  s : S H < 0
  ih : ∀ K : sys, Allowed K → CutFree K → K.card < H.card → val K ≤ 17 → S K < 0 → Target K
  fail : ¬ Target H

def NoChallenge := ∀ H : sys, ∀ M : ℕ, Challenge H M → False

theorem S_le (a : Allowed H) : S H ≤ val H := by
  rw [val_z]
  have := J_deficit a
  unfold S Num.s
  omega

theorem NoChallenge.inner (no : NoChallenge) (i : LocalInput) (he : Prior M) (mb : M ≤ 68)
    (a : Allowed H) (c : CutFree H) (m : H.card ≤ M) (v : val H ≤ 17) (s : S H < 0) :
    Target H := by
  suffices enough : ∀ n, ∀ K : sys, K.card = n → Allowed K → CutFree K → K.card ≤ M →
      val K ≤ 17 → S K < 0 → Target K from enough _ H rfl a c m v s
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K eq a c m v s
    by_contra bad
    exact no K M ⟨i,he,a,c,m,mb,v,s,
      fun L a c lt => ih L.card (lt.trans_eq eq) L rfl a c (lt.le.trans m),bad⟩

theorem NoChallenge.outer (no : NoChallenge) (i : LocalInput) (mb : M ≤ 68) : Prior M := by
  induction M with
  | zero => intro H _ _ h;omega
  | succ M ih =>
    intro H a c m
    have hyp := ih (by omega)
    by_contra! bad
    have := S_le a
    exact (not_le.mpr bad) (no.inner i hyp (by omega) a c (by omega) (by omega) (by omega)).pos

theorem Target.chamber (h : Target H) : (verts H).card = 9 ∨ (verts H).card % 4 = 1 := by
  rcases h.form with nine|⟨a,q,_,_,eq⟩
  · exact .inl nine.verts
  have := Num.shape_congruence eq
  omega

theorem NoChallenge.subcubic (no : NoChallenge) (i : LocalInput) : SubcubicInput := by
  intro H ha hd hn c m
  have a := Allowed.of_connected ha hd hn c.connected
  have he : Prior 68 := no.outer i le_rfl
  refine ⟨⟨?_,?_⟩,he.low_leaf i a c (by omega)⟩
  · have := he _ a c (by omega)
    rw [val_z] at this
    omega
  intro z s
  have v := val_z H
  have := (no.inner i he le_rfl a c (by omega) (by omega) s).chamber
  omega

theorem edge_lt_verts (a : Allowed H) (ne : H.Nonempty) : H.card < (verts H).card := by
  obtain ⟨x,hx,dx⟩ := a.noncubic H (Finset.Subset.refl _) ne
  have h := Finset.sum_lt_sum (s:=verts H) (f:=deg H) (g:=fun _ => (3:ℕ))
    (fun y _ => a.subcubic y) ⟨x,hx,dx⟩
  rw [sum_deg_eq a.inA.1,Finset.sum_const,smul_eq_mul] at h
  omega

namespace Challenge
variable (h : Challenge H M)
include h

theorem light : Light M (M+1) := h.prior.light h.i.atom (M+1)
theorem clear : Clear H := h.light H h.a h.c h.m (Nat.lt_succ_of_le h.m) (h.v.trans (by decide))
theorem avail : AllAvail H := h.prior.all_free h.a h.c h.m (h.v.trans (by decide))
theorem less : H.card < (verts H).card := edge_lt_verts h.a h.c.connected.1

theorem min_deg (hx : x ∈ verts H) : 2 ≤ deg H x := by
  have := h.clear.1 x
  have := one_le_deg hx
  omega

theorem degCases (hx : x ∈ verts H) : deg H x = 2 ∨ deg H x = 3 := by
  have := h.min_deg hx
  have := h.a.subcubic x
  omega

theorem low : ∃ x, deg H x = 2 := by
  obtain ⟨x,hx,dx⟩ := h.a.noncubic H (Finset.Subset.refl _) h.c.connected.1
  have := h.min_deg hx
  exact ⟨x,by omega⟩

theorem two_bound : 2*(verts H).card ≤ 3*H.card := by
  have := Finset.sum_le_sum (s:=verts H) (f:=fun _ => 2) (g:=deg H) (fun _ h' => h.min_deg h')
  rw [Finset.sum_const,smul_eq_mul,sum_deg_eq h.a.inA.1] at this
  omega

end Challenge
#print axioms NoChallenge.subcubic
end PA757.Review.Psi
