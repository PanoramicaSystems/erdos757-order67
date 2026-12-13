import Contacts
/- Independent integer checks for the 67-point argument.
   Ada Folio & Andre N., Pan Arabica Systems. -/
namespace PA757.Review
namespace Num

def z (n m t : ℤ) := 18*n + 15*m + 10 - 73*t
def s (n m t : ℤ) := 9*z n m t - 6*(n-m)
def w (n m : ℤ) := n + 4*(n-m-2)
def b (n m t : ℤ) := 3*n + 2*m - 11*t
def chamber (n m t : ℤ) : Prop :=
  0 ≤ z n m t ∧ (z n m t ≤ 1 → s n m t < 0 → n = 9 ∨ n % 4 = 1)
def lowOrder (n : ℤ) : Prop :=
  n = 3 ∨ n = 10 ∨ n = 22 ∨ n = 34 ∨ n = 38 ∨ n = 46 ∨ n = 50 ∨ n = 58
def leafBound (n m t L : ℤ) : Prop :=
  9*z n m t ≤ 54 → 0 < L → lowOrder n ∧ (n = 22 → L ≤ 1)

theorem identities (n m t : ℤ) :
    11*z n m t = 110 + 73*b n m t - 2*n - 19*(n-m) ∧
    5 * w n m = 11 * (t + 2*(n-m) - 4) + 4 + b n m t := by
  unfold z w b
  omega

theorem critical (M : ℤ) (hM : M = 65) (h : chamber 67 M 30) : False := by
  unfold chamber s z at h
  omega

/-- The only deficient execution with at least four demands in Local §3. -/
theorem five_mark_bound {h k u c F : ℤ} (hh : 4 ≤ h)
    (hk : k < h) (hu : 3*h - 4 ≤ u) (hc : 2*k - h + 1 ≤ c)
    (hF : 25*c + 45*(u - 2*k) ≤ F) (hE : F ≤ 172) :
    h = 4 ∧ k = 3 ∧ u = 8 ∧ c = 3 ∧ 165 ≤ F ∧ F - 90 - 50 ≤ 32 := by
  omega

theorem low_independent {n m t J : ℤ}
    (h0 : 0 ≤ n) (hn : n ≤ 9) (hm : 2*n ≤ 3*m) (hnm : m ≤ n-1)
    (hj : 5*J ≤ n) (hf : 9*z n m t - 2*J ≤ 17)
    (hs : s n m t < 0) (hb : -1 ≤ b n m t) :
    n = 9 ∧ m = 8 ∧ t = 4 := by
  unfold s z at hs
  unfold z at hf
  unfold b at hb
  have h1 : 0 ≤ t := by omega
  have h2 : t ≤ 4 := by omega
  by_cases h7 : n = 7 <;> interval_cases t <;> omega

def shape (n m t a q : ℤ) : Prop :=
  n = 12*a - 7 + 4*q ∧ m = 10*a - 7 + 5*q ∧ t = 5*a - 3 + 2*q

theorem shifted {n m t a q : ℤ} (hp : shape (n-4) (m-5) (t-2) a q) :
    shape n m t a (q+1) ∧ s (n-4) (m-5) (t-2) = s n m t - 15 ∧
    (n = 29 → m = 23 → q = -1) ∧
    (n = 33 → m = 28 → (a = 3 ∧ q = 0 ∧ t = 14)) := by
  unfold shape at hp ⊢
  unfold s z
  omega

theorem shape_congruence {n m t a q : ℤ} (hp : shape n m t a q) : n % 4 = 1 := by
  unfold shape at hp
  omega

/-- The last integer contradiction in Subcubic §7. Here F' is F of the
    opposite deletion. The last premise is the 33-point refinement. -/
theorem last_exception {n m t a q F' : ℤ} (ha : 2 ≤ a) (_hq : 0 ≤ q)
    (hr : 1 ≤ n-m) (hpack : 15*(n-m) ≤ n)
    (hp : shape (n-3) (m-6) (t-2) a q)
    (hs : s n m t < 0) (hf : 0 ≤ F') (hle : F' ≤ s n m t + 20)
    (h33 : n-3 = 33 → m-6 = 28 → t-2 = 14 → 8 < F') : False := by
  unfold shape at hp
  unfold s z at hs hle
  have h4 : a ≤ 4 := by omega
  interval_cases a <;> omega

/-- Restoration weight, including the first expansion at eight. -/
theorem weight {np mp s₀ u j n m : ℤ}
    (hn : n = np + 3*s₀ + 10*u + j) (hm : m = mp + s₀ + 7*u + 4*j) :
    w n m = w np mp + 11*(s₀ + 2*u - j) := by
  unfold w
  omega

def tightRows (n m t : ℤ) : Prop :=
  (n = 3 ∧ m = 1 ∧ t = 1) ∨ (n = 10 ∧ m = 7 ∧ t = 4) ∨
  (n = 14 ∧ m = 12 ∧ t = 6) ∨ (n = 17 ∧ m = 13 ∧ t = 7) ∨
  (n = 25 ∧ m = 23 ∧ t = 11)

theorem tight_parameters {n m t : ℤ} (hr : 2 ≤ n-m) (hu : n-m ≤ 4)
    (hsize : 2*(n-m) - 1 ≤ n) (hb : b n m t = 0) (hz : chamber n m t)
    (h21 : n = 21 → m = 18 → t = 9 → False) : tightRows n m t := by
  obtain ⟨hZ,hC⟩ := hz
  have hi := (identities n m t).1
  have hk : n + 4*(n-m) = 11*(n-2*t) := by unfold b at hb; omega
  let k := n-2*t
  have hh1 : n = 11*k - 4*(n-m) := by dsimp [k]; omega
  have hh2 : t = 5*k - 2*(n-m) := by dsimp [k]; omega
  have h36 : n ≠ 36 := by
    intro h
    have h2 : n-m=2 := by omega
    have hbad := hC (by omega) (by unfold s; omega)
    omega
  have hh : n - m = 2 ∨ n - m = 3 ∨ n - m = 4 := by omega
  clear_value k
  clear hC
  unfold tightRows
  rcases hh with h|h|h
  · have hc : k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hc with h1|h2|h3
    · left; omega
    · right; right; left; omega
    · right; right; right; right; omega
  · have hc : k = 2 ∨ k = 3 := by omega
    rcases hc with h2|h3
    · right; left; omega
    · exact (h21 (by omega) (by omega) (by omega)).elim
  · right; right; right; left; omega

theorem tight_leaf {n m t L : ℤ} (hr : tightRows n m t) (hleaf : leafBound n m t L)
    (hL : 0 < L) : n = 3 ∨ n = 10 := by
  unfold tightRows at hr
  unfold leafBound lowOrder z at hleaf
  omega

theorem positive_weight {n m t L : ℤ} (hr : 2 ≤ n-m) (hu : n-m ≤ 7)
    (hsize : 9*(n-m) ≤ 4*n) (hb : b n m t = 1) (hz : chamber n m t)
    (hd : 4*L ≤ 3*(n-m)) (hleaf : leafBound n m t L) :
    w n m + 11*L ≤ 56 ∧ ∀ q : ℤ, w n m + 11*q = 67 → 28 ≤ n + 7*(q-1) := by
  obtain ⟨hid,hcongr⟩ := identities n m t
  have h0 := hz.1
  have hc := hz.2
  unfold s at hc
  have hW : w n m ≤ 56 := by
    unfold w at *
    omega
  constructor
  · by_cases hl : 0 < L
    · by_cases h : 9*z n m t ≤ 54
      · obtain ⟨hlist,h22⟩ := hleaf h hl
        unfold lowOrder at hlist
        unfold w at *
        omega
      · unfold w at *
        omega
    · omega
  · intro q hq
    unfold w at *
    omega

theorem eight_weight {n m L : ℤ}
    (cases : (n = 12 ∧ m = 10 ∧ L ≤ 2) ∨
             (n = 19 ∧ m = 16 ∧ L ≤ 2) ∨ (n = 23 ∧ m = 21 ∧ L ≤ 1) ∨
             (n = 26 ∧ m = 22 ∧ L ≤ 1) ∨ (n = 34 ∧ m = 32 ∧ L ≤ 1) ∨
             (n = 15 ∧ m = 11 ∧ L ≤ 3) ∨ (n = 22 ∧ m = 17 ∧ L ≤ 2) ∨
             (n = 29 ∧ m = 23 ∧ L ≤ 1)) :
    w n m + 11*L ≤ 56 ∧ ∀ q : ℤ, w n m + 11*q = 67 → 28 ≤ n + 7*(q-1) := by
  unfold w
  constructor
  · omega
  · intro q hq; omega

#print axioms five_mark_bound
#print axioms low_independent
#print axioms last_exception
#print axioms tight_parameters
#print axioms tight_leaf
#print axioms positive_weight
#print axioms eight_weight

end Num
end PA757.Review
