module

public import FourGraph

/-!
Pan Arabica Systems, private, 12 December 2026.
If all four witnesses are four-cycles, the eight links are forced.
-/

@[expose] public section
namespace PA757.Four.Paint

variable {C V : Type*} {G : Paint C V} {i j k l : C} {a b c d e f x y z : V}

/-- Orient a cycle from either edge of the repeated colour. -/
theorem touch (h : G.E i x y) (r : G.Rect i j k) (hij : i ≠ j) :
    (∃ u v, G.E j x u ∧ G.E i u v ∧ G.E k y v) ∨
    (∃ u v, G.E j y u ∧ G.E i u v ∧ G.E k x v) := by
  obtain ⟨a,b,c,d,ab,cd,ac,bd⟩ := r
  obtain ⟨_,nac,nad,_,_,_⟩ := corners ab cd ac bd hij
  rcases G.two ab cd nac nad h with rfl|rfl|rfl|rfl
  · obtain rfl := G.unique ab h
    exact Or.inl ⟨c,d,ac,cd,bd⟩
  · obtain rfl := G.unique (G.rev ab) h
    exact Or.inr ⟨c,d,ac,cd,bd⟩
  · obtain rfl := G.unique cd h
    exact Or.inl ⟨a,b,G.rev ac,ab,G.rev bd⟩
  · obtain rfl := G.unique (G.rev cd) h
    exact Or.inr ⟨a,b,G.rev ac,ab,G.rev bd⟩

/-- A colour cannot serve as centre for two different triples. -/
theorem noTwice (h : D4 i j k l) (r : G.Rect i j k) (r' : G.Rect i j l) : False := by
  obtain ⟨a,b,c,d,ab,cd,ac,bd⟩ := r
  obtain ⟨ij,_,_,jk,_,kl⟩ := h
  obtain ⟨nab,nac,nad,_,_,_⟩ := corners ab cd ac bd ij
  rcases touch ab r' ij with ⟨u,v,au,uv,bv⟩|⟨u,v,bu,uv,av⟩
  · obtain rfl := G.unique ac au
    obtain rfl := G.unique cd uv
    exact kl (G.mono bd bv)
  · rcases G.two ab cd nac nad uv with rfl|rfl|rfl|rfl
    · exact ij (G.mono (G.rev ab) bu)
    · exact G.ne bu rfl
    · exact nab (G.unique (G.rev ac) (G.rev bu))
    · exact jk (G.mono bu bd)

/-- Standardize the two cycles at mutually incident colours.
The second possible orientation simply interchanges the two links of i. -/
theorem mutualPair (h : D4 i j k l) (r : G.Rect i j k) (s : G.Rect j i l) :
    ∃ a b c d e, G.E i a b ∧ G.E i c d ∧ G.E j a c ∧
       G.E j b e ∧ G.E k b d ∧ G.E l c e := by
  obtain ⟨a,b,c,d,ab,cd,ac,bd⟩ := r
  rcases touch ac s h.1.symm with ⟨u,v,au,uv,cv⟩|⟨u,v,cu,uv,av⟩
  · obtain rfl := G.unique ab au
    exact ⟨a,_,c,d,v,ab,cd,ac,uv,bd,cv⟩
  · obtain rfl := G.unique cd cu
    exact ⟨c,_,a,b,v,cd,ab,G.rev ac,uv,G.rev bd,av⟩

/-- If the omitted colours make two transpositions, A must
carry all four colours, exceeding the degree bound. -/
theorem noSwaps (h : D4 i j k l) (r : G.Rect i j k) (s : G.Rect j i l)
    (t : G.Rect k i l) (u : G.Rect l j k) : False := by
  obtain ⟨a,b,c,d,e,ab,cd,ac,be,bd,ce⟩ := mutualPair h r s
  have hk : ∃ z, G.E k a z := by
    rcases touch bd t h.2.1.symm with ⟨v,w,bv,vw,dw⟩|⟨v,w,dv,vw,bw⟩
    · have hv := G.unique (G.rev ab) bv
      subst v
      exact ⟨w,vw⟩
    · have hv := G.unique (G.rev cd) dv
      subst v
      exact (full (G.rev ac) cd ce vw (by grind [D4])).elim
  obtain ⟨z,az⟩ := hk
  rcases touch ce u (by grind [D4]) with ⟨v,w,cv,vw,ew⟩|⟨v,w,ev,vw,cw⟩
  · have hv := G.unique (G.rev ac) cv
    subst v
    exact full ab ac az vw h
  · have hv := G.unique (G.rev be) ev
    subst v
    exact full (G.rev ab) be bd vw h


theorem forcedBlock {P : C → Prop} (h : D4 i j k l)
    (pi : P i) (pj : P j) (pk : P k) (pl : P l)
    (r : G.Rect i j k) (s : G.Rect j i l) (t : G.Rect k j l) : G.Block P := by
  obtain ⟨a,b,c,d,e,ab,cd,ac,be,bd,ce⟩ := mutualPair h r s
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := h
  rcases touch bd t jk.symm with ⟨v,f,bv,vf,df⟩|⟨v,w,dv,vw,bw⟩
  · have hv := G.unique be bv
    subst v
    have h1 := corners ab cd ac bd ij
    have h2 := corners ac be ab ce ij.symm
    have h3 := corners bd vf be df jk.symm
    have h4 := corners ce df cd vf il.symm
    have af : a ≠ f := by
      rintro rfl
      exact full ab ac (G.rev vf) (G.rev df) ⟨ij,ik,il,jk,jl,kl⟩
    exact ⟨i,j,k,l,pi,pj,pk,pl,⟨ij,ik,il,jk,jl,kl⟩,
      a,b,c,d,e,f,by grind [D4,D6],ab,cd,ac,be,bd,vf,ce,df⟩
  · have h1 := corners ab cd ac bd ij
    have h2 := corners ac be ab ce ij.symm
    have h3 : d ≠ e := notSame bd be jk.symm
    have ht := G.two ac be (by grind [D4]) (by grind [D4]) dv
    grind [D4]


def Cycles (G : Paint C V) (P : C → Prop) : Prop :=
  ∀ {i j k l}, P i → P j → P k → P l → D4 i j k l →
    G.Rect i j k ∨ G.Rect j i k ∨ G.Rect k i j

theorem pairBlock {P : C → Prop} (loops : G.Cycles P) (h : D4 i j k l)
    (pi : P i) (pj : P j) (pk : P k) (pl : P l)
    (r : G.Rect i j k) (s : G.Rect j i l) : G.Block P := by
  rcases loops pi pk pl pj (by grind [D4]) with u|t|v
  · exact (noTwice (by grind [D4]) r.flip u).elim
  · rcases loops pj pk pl pi (by grind [D4]) with u|u|u
    · exact (noTwice (by grind [D4]) s.flip u.flip).elim
    · exact (noTwice (by grind [D4]) t.flip u.flip).elim
    · exact (noSwaps h r s t u).elim
  · rcases loops pj pk pl pi (by grind [D4]) with u|u|u
    · exact (noTwice (by grind [D4]) s.flip u.flip).elim
    · exact forcedBlock h pi pj pk pl r s u
    · exact (noTwice (by grind [D4]) v.flip u.flip).elim

theorem oneBlock {P : C → Prop} (loops : G.Cycles P) (h : D4 i j k l)
    (pi : P i) (pj : P j) (pk : P k) (pl : P l) (r : G.Rect i j k) : G.Block P := by
  rcases loops pi pj pl pk (by grind [D4]) with u|s|v
  · exact (noTwice h r u).elim
  · exact pairBlock loops h pi pj pk pl r s
  · rcases loops pi pk pl pj (by grind [D4]) with u|s|w
    · exact (noTwice (by grind [D4]) r.flip u).elim
    · exact pairBlock loops (by grind [D4]) pi pk pj pl r.flip s
    · exact (noTwice (by grind [D4]) v w).elim

theorem cyclesBlock {P : C → Prop} (loops : G.Cycles P) (h : D4 i j k l)
    (pi : P i) (pj : P j) (pk : P k) (pl : P l) : G.Block P := by
  rcases loops pi pj pk pl h with r|r|r
  · exact oneBlock loops h pi pj pk pl r
  · exact oneBlock loops (by grind [D4]) pj pi pk pl r
  · exact oneBlock loops (by grind [D4]) pk pi pj pl r

end PA757.Four.Paint
