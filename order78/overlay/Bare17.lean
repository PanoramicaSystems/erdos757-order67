/- Private experimental modification. Unbounded induction trial. -/
import Close22
/- The 17-point subcubic classification by an actual split at two contact points.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
open PA757.Four
variable {H K R A B D L F : sys} {G G' : Grid} {f g : ℕ → ℝ}
  {x y z u v w p q i j a b : ℝ} {e r s I X : link} {d : ℝ → ℕ} {M N : ℕ}

theorem rooted17 (ak : Allowed K) (c : CutFree K) (v : Vector K 17 13 7) : Roots17 K := by
  have he : Prior 68 := no_challenge.outer local_checked
  have m := v.edges
  exact (no_challenge.inner local_checked he ak c (by omega)
    (by rw [val_eq,v.verts,v.edges,v.cover];omega)
    (by unfold S Num.s Num.z;rw [v.verts,v.edges,v.cover];decide)).at17 v

def pin (k l i : ℕ) := if i = 1 then k else if i = 2 then l else i+7

def plainGrid (G G' : Grid) (a : ℕ × ℕ) := G ++ rename (pin a.1 a.2) G'.tail

def plainList : List Grid :=
  atomTens.flatMap fun G => atomTens.flatMap fun G' =>
    arms.map fun a => plainGrid G G' a

def linkTens (f g : ℕ → ℝ) (i : ℕ) := if i < 10 then f i else g (i-7)

theorem pin_map (c : Label K G g) (h : G ∈ atomTens) {k l : ℕ}
    (hk : k < 10) (hl : l < 10) (eq1 : g 1 = f k) (eq2 : g 2 = f l) :
    build (linkTens f g) (rename (pin k l) G.tail) = K.erase {g 0,g 1,g 2} := by
  rw [build_rename]
  apply c.lower (List.mem_cons_of_mem ten4 h)
  intro i hi _
  by_cases one : i = 1
  · simp [pin,one,linkTens,hk,eq1]
  by_cases two : i = 2
  · simp [pin,two,linkTens,hl,eq2]
  simp [pin,one,two,linkTens,show ¬ i+7 < 10 by omega]

theorem plain_charts (r : Roots17 H) : Shown plainList H := by
  obtain ⟨A,B,x,y,z,eq,aa,ca,va,hx,hy,dx,dy,ip,hz,ab,cb,vb,dz⟩ := r
  have v := local_checked.ten_is aa ca va (.inr ⟨x,hx,y,hy,dx,dy,ip⟩)
  have t : Core A := ⟨aa,ca,v,(show Prior 68 from no_challenge.outer local_checked).all_free
    aa ca (by rw [va.edges];decide) (by rw [val_eq,va.verts,va.edges,va.cover];omega)⟩
  obtain ⟨G,hg,f,c⟩ := labels aa ca v
  obtain ⟨G',hg',g,c'⟩ := labels ab cb vb
  obtain ⟨k,l,kl,xk,yl⟩ := c.arm (t.hot hx hy dx dy ip)
  have e : ({x,y,z}:link) ∈ insert {x,y,z} B := Finset.mem_insert_self ..
  obtain ⟨zg,pol⟩ := c'.poles dz e ab.inA
  have no := fresh_notMem hz (show z ∈ ({x,y,z}:link) by simp)
  have e0 := leaf_only c'.leaf c'.support (by simp) e (by rw [zg];simp)
  have tail : (insert {x,y,z} B : sys).erase {g 0,g 1,g 2} = B := by
    conv_lhs => arg 2;rw [← e0]
    exact Finset.erase_insert no
  have pick : ∃ i j, (i,j) ∈ arms ∧ g 1 = f i ∧ g 2 = f j := by
    rcases pol with p|p
    · exact ⟨k,l,kl,p.1.symm.trans xk,p.2.symm.trans yl⟩
    exact ⟨l,k,by simp [arms] at kl ⊢;omega,p.2.symm.trans yl,p.1.symm.trans xk⟩
  obtain ⟨k,l,kl,g1,g2⟩ := pick
  have ks : k < 10 ∧ l < 10 := by simp [arms] at kl;omega
  have left : build (linkTens f g) G = A :=
    (build_congr c.small (fun _ h => by simp [linkTens,h])).trans c.eq.symm
  refine ⟨_,List.mem_flatMap.mpr ⟨G,hg,List.mem_flatMap.mpr ⟨G',hg',
    List.mem_map.mpr ⟨(k,l),kl,rfl⟩⟩⟩,linkTens f g,?_⟩
  simp only [plainGrid,build_append,left,pin_map c' hg' ks.1 ks.2 g1 g2,tail,eq]

#print axioms rooted17
#print axioms plain_charts
end PA757.Review.Tables
