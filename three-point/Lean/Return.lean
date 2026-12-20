import StageOne
namespace Descent.Forward
open Liu757 OpenProblemsLab.HY
set_option maxHeartbeats 1200000
set_option linter.concreteInstances false
variable {H A B E F : Fam} {V W T U e f : Pts} {s r a b c d x y z w : ℕ}
variable {R M N D : Fam} {u v : ℕ}
variable {t : Fin 3} {g : Fin 9 → ℕ}
variable {P Q : Pts}

namespace Stripped
variable (p : Stripped R D N M u v a b c d x y t g)
include p


lemma sub : M ⊆ N := by rw [p.eq]; exact del_subset ..
lemma off : u ∉ verts N := by
  have m := p.st.br.sub
  rw [p.st.br.lower.eq] at m
  exact fun h => noSelf R u (verts_mono m h)

lemma fiveD (i : ℕ) (h : i ∈ ({v,a,b,c,d} : Pts)) : deg D i = 1 := by
  have u' := p.st.br.lower
  have nd : [u,v,a,b,c,d].Nodup := by
    have notu : u ∉ ({v,a,b,c,d} : Pts) := fun h' => p.off (p.st.five.sub h')
    simp at notu
    have w' := p.five.nd
    simp [List.nodup_cons] at w' ⊢; grind
  apply u'.live
  simp [List.nodup_cons] at nd h ⊢
  grind

lemma notLink (l : Duo D x P Q) (i : ℕ) (h : i ∈ ({v,a,b,c,d} : Pts)) : i ∉ P := by
  intro ip
  have m := p.fiveD i h
  obtain ⟨e,he,ie⟩ := mem_verts.mp (p.st.five.sub h)
  obtain ⟨f,_,_,uniq⟩ := LeafProof.unique_edge m
  have eq := (uniq e (p.st.br.sub he) ie).trans
    (uniq _ l.left (Finset.mem_insert_of_mem ip)).symm
  have xe : x ∈ e := by rw [eq]; simp
  exact p.st.br.off (subset_verts he xe)

lemma outside (l : Duo D x P Q) (help : Helpful g t P Q z) :
    z ∉ ({v,a,b,c,d} : Pts) := by
  intro hz
  rcases Finset.mem_union.mp help.1 with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact p.out z hz h
    exact p.notLink l z hz h
  exact p.notLink l.swap z hz h

lemma gift (l : Duo D x P Q) (help : Helpful g t P Q z) (cov : IsTransversal M T) (zt : z ∈ T) :
    ∃ U, IsTransversal D U ∧ T ⊆ U ∧ U.card ≤ T.card + 3 := by
  rw [p.eq,p.st.br.eq] at cov
  have b' := p.whole
  rw [p.st.br.eq] at b'
  exact l.help b' help cov zt

lemma giftBad (l : Duo D x P Q) (help : Helpful g t P Q z) : Forced M z := by
  rintro ⟨T,t',zt⟩
  obtain ⟨U,h,_,ct⟩ := p.gift l help t'.1 zt
  have := tau_le h
  have := p.st.br.lower.cost
  have := p.cost
  have := t'.2
  omega

lemma giftLive (l : Duo D x P Q) (help : Helpful g t P Q z) : z ∈ verts M := by
  have b' := p.whole
  rw [p.st.br.eq] at b'
  have sub : verts M ⊆ (verts D).erase x \ Block.inside g := by
    rw [p.eq,p.st.br.eq]
    exact LeafProof.ground_del (delGround (Finset.Subset.refl _) _) _
  have := Finset.card_erase_add_one p.st.br.vx
  have := Finset.card_sdiff_add_card_eq_card
    (b'.rem.used.trans (delGround (Finset.Subset.refl _) x))
  have := p.st.br.lower.vc
  have := p.vc
  have := p.whole.rem.seven
  rw [Finset.eq_of_subset_of_card_le sub (by omega)]
  exact l.helpfulGround b' help

lemma giftTest (l : Duo D x P Q) (help : Helpful g t P Q z) : Obstruct M z v a b c d := by
  intro T cov one two three
  have promote (U : Pts) (h : IsTransversal R U) (sub : T ⊆ U) (ct : U.card ≤ T.card + 4)
      (ok : u ∈ U ∨ v ∈ U) : τ M + 2 ≤ T.card := by
    have := p.st.pat.obs U h ok (two.imp (@sub a) (@sub b)) (three.imp (@sub c) (@sub d))
    have := p.cost
    omega
  rcases one with zt|vt
  · obtain ⟨U,h,sub,ct⟩ := p.gift l help cov zt
    exact promote _ (p.st.restoreU h) (sub.trans (Finset.subset_insert ..))
      (by have := Finset.card_insert_le u U; omega) (Or.inl (Finset.mem_insert_self ..))
  rw [p.eq] at cov
  obtain ⟨U,h,sub,ct⟩ := p.whole.lift cov
  exact promote _ (p.st.restoreX h) (sub.trans (Finset.subset_insert ..))
    (by have := Finset.card_insert_le x U; omega) (Or.inr (Finset.mem_insert_of_mem (sub vt)))

variable [laws : Laws]
include laws

lemma contact (l : Duo D x P Q) : ¬ Disjoint (P ∪ Q) (Block.inside g) := by
  intro d'
  have b' := p.whole
  rw [p.st.br.eq] at b'
  have wd := l.miss b' d'
  apply p.st.pat.defend (f := {u,x,y}) wd p.st.dsub
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact fun q => p.off (p.whole.rem.used q)
    exact wd.leaf (p.fiveD i hi)
  intro e he n _
  apply p.st.bud.uniq he
  by_contra h
  rw [p.st.br.lower.eq] at n
  exact n (memD.mpr ⟨he,h⟩)

lemma back (l : Duo D x P Q) (help : Helpful g t P Q z) : Pattern M z v a b c d := by
  have sz : 16 ≤ (verts M).card := by have := p.st.pat.largeOrder; have := p.vc; omega
  have n : z ≠ v := fun e' => p.outside l help (by simp [e'])
  have f := p.five
  have ct : ({v,a,b,c,d} : Pts).card = 5 := by simpa using List.toFinset_card_of_nodup f.nd
  have field' : Field M {v,a,b,c,d} :=
    ⟨p.h,p.gap,by omega,by omega,f.live,f.bad⟩
  have bad := p.giftBad l help
  have ap := field'.nonadjacent (show v ∈ ({v,a,b,c,d} : Pts) by simp) bad n
  have nd := f.nd
  simp [List.nodup_cons] at nd
  exact ⟨p.h,p.gap,by omega,
    ⟨p.giftLive l help,f.sub (by simp),n,fun _ he hz hv => ap _ he hv hz,bad,f.bad _ (by simp)⟩,
    ⟨f.sub (by simp),f.sub (by simp),by grind,f.ab,f.bad _ (by simp),f.bad _ (by simp)⟩,
    ⟨f.sub (by simp),f.sub (by simp),by grind,f.cd,f.bad _ (by simp),f.bad _ (by simp)⟩,
    p.giftTest l help⟩

lemma impossible (least : LeastHost H) (ord : (verts H).card = (verts R).card + 7) : False := by
  obtain ⟨P,Q,l⟩ := duo p.st.br.lower.h.q p.dx
  have b' := p.whole
  rw [p.st.br.eq] at b'
  obtain ⟨z,_,_,help,_⟩ := l.contacts b' (p.contact l)
  exact (p.back l help).smaller least (by have := p.vc; omega)

