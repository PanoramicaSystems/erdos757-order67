module

public import FourCycle

/-!
Pan Arabica Systems, private, 12 December 2026.
Four witnesses cannot include a star. The side of a star consumes a
degree at each end; this constraint is essential in the proof.
-/

@[expose] public section
namespace PA757.Four.Paint

variable {C V : Type*} {G : Paint C V} {i j k l : C} {a b c d e f x y z : V}

/-- A first star at x, with the fourth colour l absent from x. -/
structure Hub (G : Paint C V) (i j k l : C) (x a b c : V) : Prop where
  neq : D4 i j k l
  ia : G.E i x a
  jb : G.E j x b
  kc : G.E k x c
  side : G.S a b c

namespace Hub
variable (h : G.Hub i j k l x a b c)
include h

theorem swap : G.Hub j i k l x b a c :=
  ⟨by have := h.neq; grind [D4],h.jb,h.ia,h.kc,G.s12 h.side⟩
theorem flip : G.Hub i k j l x a c b :=
  ⟨by have := h.neq; grind [D4],h.ia,h.kc,h.jb,G.s23 h.side⟩

theorem noNew (hl : G.E l x z) : False := full h.ia h.jb h.kc hl h.neq

theorem noSide (hs : G.S x y z) : False :=
  endsNe hs (G.rev h.ia) (G.rev h.jb) (G.rev h.kc) h.neq.1 h.neq.2.1 h.neq.2.2.2.1

theorem off (hl : G.E l y z) : x ≠ y := by
  rintro rfl
  exact h.noNew hl

theorem away (hs : G.S d e f) : x ≠ d := by
  rintro rfl
  exact h.noSide hs

/-- Any cycle on i,j,l centred at i must pass through x. -/
theorem atCenter (r : G.Rect i j l) : ∃ z, G.E i b z ∧ G.E l a z := by
  rcases touch h.ia r h.neq.1 with ⟨v,w,xv,vw,aw⟩|⟨v,w,av,vw,xw⟩
  · have hv := G.unique h.jb xv
    subst v
    exact ⟨w,vw,aw⟩
  · exact (h.noNew xw).elim

/-- Both ends of the second i-link lie on l-links in a cycle
centred at l. -/
theorem atFourth (r : G.Rect l i j) (h' : G.E i y z) (xy : x ≠ y) (xz : x ≠ z) :
    ∃ w, G.E l y w := by
  obtain ⟨p,q,u,v,pq,uv,pu,qv⟩ := r
  rcases sameAway h.ia h' pu xy (h.off pq) xz (h.off uv) with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨q,pq⟩
  · exact ⟨v,uv⟩

/-- If yz is the second i-link, any new star using i must be based
at one of its ends. -/
theorem atStar (r : G.Star i j l) (h' : G.E i y z) (xy : x ≠ y) (xz : x ≠ z) :
    (∃ u v, G.E j y u ∧ G.E l y v ∧ G.S z u v) ∨
    (∃ u v, G.E j z u ∧ G.E l z v ∧ G.S y u v) := by
  obtain ⟨p,q,u,v,pq,pu,pv,s⟩ := r
  rcases sameAway h.ia h' pq xy (h.off pv) xz (h.away s) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨u,v,pu,pv,s⟩
  · exact Or.inr ⟨u,v,pu,pv,s⟩

/-- A cycle with centre i would block every witness for i,k,l. -/
theorem noAt (r : G.Rect i j l) (w : G.Witness i k l) : False := by
  have h4 := h.neq
  obtain ⟨z,bz,az⟩ := h.atCenter r
  have xb := G.ne h.jb
  have xz := h.off (G.rev az)
  rcases w with s|s|s|s
  · rcases h.flip.atStar s bz xb xz with ⟨u,v,bu,bv,_⟩|⟨u,v,zu,zv,ss⟩
    · exact endsNe (G.s12 h.side) h.jb (G.rev bz) (G.rev bv)
        (by grind [D4]) (by grind [D4]) (by grind [D4])
    · have hv := G.unique (G.rev az) zv
      subst v
      have hu := G.last (G.s12 h.side) (G.s23 ss)
      subst u
      exact xz (G.unique (G.rev h.kc) (G.rev zu))
  · obtain ⟨v,cv,av⟩ := h.flip.atCenter s
    have hv := G.unique az av
    subst v
    exact notSame h.jb h.kc (by grind [D4]) (G.unique (G.rev bz) (G.rev cv))
  · obtain ⟨v,av,cv⟩ := h.flip.swap.atCenter s
    exact endsNe h.side h.ia (G.rev az) (G.rev av)
      (by grind [D4]) (by grind [D4]) (by grind [D4])
  · obtain ⟨v,bv⟩ := h.flip.atFourth s bz xb xz
    exact endsNe (G.s12 h.side) h.jb (G.rev bz) (G.rev bv)
      (by grind [D4]) (by grind [D4]) (by grind [D4])

theorem down (u : G.Witness i j l) (v : G.Witness i k l) (w : G.Witness j k l) :
    G.Star i j l ∨ G.Rect l i j := by
  rcases u with s|s|s|s
  · exact Or.inl s
  · exact (h.noAt s v).elim
  · exact (h.swap.noAt s w).elim
  · exact Or.inr s

/-- The other two stars sharing a colour must be joined by that
colour's remaining edge. -/
theorem spine (zu : G.E l z d) (zv : G.E l y e) (za : G.E i z f)
    {w : V} (ya : G.E i y w) {p q r s : V}
    (sz : G.S f p q) (sy : G.S w r s) (zy : z ≠ y) : G.E i z y := by
  rcases sameAway h.ia za ya (h.off zu) (h.off zv) (h.away sz) (h.away sy) with h'|h'
  · exact (zy h'.1).elim
  · exact h'.2 ▸ za

/-- Four stars would force a triangle of three centres; each
centre would need a fourth-colour edge, but only two exist. -/
theorem noThree (u : G.Star i j l) (v : G.Star i k l) (w : G.Star j k l) : False := by
  have h4 := h.neq
  obtain ⟨p,pi,pj,pl,hpi,hpj,hpl,sp⟩ := u
  obtain ⟨q,qi,qk,ql,hqi,hqk,hql,sq⟩ := v
  obtain ⟨r,rj,rk,rl,hrj,hrk,hrl,sr⟩ := w
  have pq : p ≠ q := by
    rintro rfl
    exact full hpi hpj hqk hpl h4
  have pr : p ≠ r := by
    rintro rfl
    exact full hpi hpj hrk hpl h4
  have qr : q ≠ r := by
    rintro rfl
    exact full hqi hrj hqk hql h4
  have epq := h.spine hpl hql hpi hqi sp sq pq
  have epr := h.swap.spine hpl hrl hpj hrj (G.s12 sp) sr pr
  have eqr := h.flip.swap.spine hql hrl hqk hrk (G.s12 sq) (G.s12 sr) qr
  have np : p ≠ ql := notSame (G.rev epq) hql (by grind [D4])
  have nrp : pl ≠ r := notSame hpl epr (by grind [D4])
  have nrq : ql ≠ r := notSame hql eqr (by grind [D4])
  rcases G.two hpl hql pq np hrl with a|a|a|a <;> grind

omit h in
private theorem diagonal {u v p q m : V} (kl : k ≠ l)
    (ab : G.E l a b) (cd : G.E l c d)
    (h1 : (a = p ∧ c = u) ∨ (a = u ∧ c = p))
    (h2 : (b = q ∧ d = v) ∨ (b = v ∧ d = q))
    (pq : G.E k p q) (s : G.S u q m) : False := by
  rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact kl (G.mono pq ab)
  · exact G.apart s cd
  · exact G.apart s ab
  · exact kl (G.mono pq cd)

theorem noCycleTwoStars (u : G.Rect l i j) (v : G.Star i k l) (w : G.Star j k l) :
    False := by
  have h4 := h.neq
  obtain ⟨t,r,v',s,tr,vs,tv,rs⟩ := u
  obtain ⟨p,pi,pk,pl,hpi,hpk,hpl,sp⟩ := v
  obtain ⟨q,qj,qk,ql,hqj,hqk,hql,sq⟩ := w
  have pq : p ≠ q := by
    rintro rfl
    exact full hpi hqj hpk hpl h4
  have epq := h.flip.swap.spine hpl hql hpk hqk (G.s12 sp) (G.s12 sq) pq
  have h1 := sameAway h.ia tv hpi (h.off tr) (h.off hpl) (h.off vs) (h.away sp)
  have h2 := sameAway h.jb rs hqj (h.off (G.rev tr)) (h.off hql)
    (h.off (G.rev vs)) (h.away sq)
  have hp := G.unique epq hpk
  subst pk
  exact diagonal (by grind [D4]) tr vs h1 h2 epq sp

end Hub

theorem Star.swap (s : G.Star i j k) : G.Star j i k := by
  obtain ⟨x,a,b,c,ha,hb,hc,hs⟩ := s
  exact ⟨x,b,a,c,hb,ha,hc,G.s12 hs⟩

theorem noStar (h : D4 i j k l) (s : G.Star i j k) (u : G.Witness i j l)
    (v : G.Witness i k l) (w : G.Witness j k l) : False := by
  obtain ⟨x,a,b,c,ha,hb,hc,hs⟩ := s
  have hub : G.Hub i j k l x a b c := ⟨h,ha,hb,hc,hs⟩
  have d1 := hub.down u v w
  have d2 := hub.flip.down v u w.swap
  have d3 := hub.swap.flip.down w u.swap v.swap
  rcases d1 with s1|q1
  · rcases d2 with s2|q2
    · rcases d3 with s3|q3
      · exact hub.noThree s1 s2 s3
      · exact hub.swap.flip.noCycleTwoStars q3 s1.swap s2.swap
    · rcases d3 with s3|q3
      · exact hub.flip.noCycleTwoStars q2 s1 s3.swap
      · exact noTwice (by grind [D4]) q2.flip q3.flip
  · rcases d2 with s2|q2
    · rcases d3 with s3|q3
      · exact hub.noCycleTwoStars q1 s2 s3
      · exact noTwice (by grind [D4]) q1.flip q3
    · exact noTwice (by grind [D4]) q1 q2

theorem forced {P : C → Prop}
    (w : ∀ {i j k}, P i → P j → P k → i ≠ j → i ≠ k → j ≠ k → G.Witness i j k)
    (h : D4 i j k l) (pi : P i) (pj : P j) (pk : P k) (pl : P l) : G.Block P := by
  apply cyclesBlock _ h pi pj pk pl
  intro i j k l pi pj pk pl h
  rcases w pi pj pk (by grind [D4]) (by grind [D4]) (by grind [D4]) with s|s
  · exact (noStar h s (w pi pj pl (by grind [D4]) (by grind [D4]) (by grind [D4]))
         (w pi pk pl (by grind [D4]) (by grind [D4]) (by grind [D4]))
         (w pj pk pl (by grind [D4]) (by grind [D4]) (by grind [D4]))).elim
  · exact s

end PA757.Four.Paint
