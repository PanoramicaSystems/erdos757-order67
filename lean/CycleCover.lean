module

public import CycleClosed

/-! Pan Arabica Systems. The six-label configuration has a four-point transversal. -/
@[expose] public section
open E757
namespace PA757.Cycles
variable {α : Type*} [DecidableEq α] {H : System α}
  {x y z w u v a b c d p q r t : α} {e f g : Finset α}

theorem Hex.cover (h : Hex H t r x y z w) (s : Frame H) : tau H ≤ 4 := by
  obtain ⟨xy,xz,yz⟩ := triple_ne s.L h.xyz
  obtain ⟨yr,yw,rw⟩ := triple_ne s.L h.yrw
  obtain ⟨tr,tx,rx⟩ := triple_ne s.L h.trx
  obtain ⟨tw,tz,wz⟩ := triple_ne s.L h.twz
  obtain ⟨ty,rz,xw⟩ := h.far s
  obtain ⟨a,ha⟩ := h.tr
  obtain ⟨b,hb⟩ := h.yz
  let V : Finset α := {t,r,x,y,z,w}
  let T : Finset α := {x,w,a,b}
  have hv : ∀ i ∈ V, deg H i = 3 := by
    intro i hi
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.tr.dx
    · exact h.rx.dx
    · exact h.xy.dx
    · exact h.yz.dx
    · exact h.zw.dx
    · exact h.wt.dx
  have kxyz : Core H V T {x,y,z} :=
    ⟨h.xyz,by simp [Finset.insert_subset_iff,V],x,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have kyrw : Core H V T {y,r,w} :=
    ⟨h.yrw,by simp [Finset.insert_subset_iff,V],w,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have ktrx : Core H V T {t,r,x} :=
    ⟨h.trx,by simp [Finset.insert_subset_iff,V],x,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have ktwz : Core H V T {t,w,z} :=
    ⟨h.twz,by simp [Finset.insert_subset_iff,V],w,Finset.mem_inter.mpr ⟨by simp,by simp [T]⟩⟩
  have nt : ({t,r,x} : Finset α) ≠ {t,w,z} := by
    intro he
    have hm : r ∈ ({t,w,z} : Finset α) := by rw [← he]; simp
    simp [tr.symm,rw,rz] at hm
  have nr : ({y,r,w} : Finset α) ≠ {t,r,x} := by
    intro he
    have hm : y ∈ ({t,r,x} : Finset α) := by rw [← he]; simp
    simp [ty.symm,yr,xy.symm] at hm
  have nx : ({x,y,z} : Finset α) ≠ {t,r,x} := by
    intro he
    have hm : y ∈ ({t,r,x} : Finset α) := by rw [← he]; simp
    simp [ty.symm,yr,xy.symm] at hm
  have ny : ({x,y,z} : Finset α) ≠ {y,r,w} := by
    intro he
    have hm : x ∈ ({y,r,w} : Finset α) := by rw [← he]; simp
    simp [xy,rx.symm,xw] at hm
  have nz : ({x,y,z} : Finset α) ≠ {t,w,z} := by
    intro he
    have hm : x ∈ ({t,w,z} : Finset α) := by rw [← he]; simp
    simp [tx.symm,xw,xz] at hm
  have nw : ({y,r,w} : Finset α) ≠ {t,w,z} := by
    intro he
    have hm : y ∈ ({t,w,z} : Finset α) := by rw [← he]; simp
    simp [ty.symm,yw,yz] at hm
  have ft : Handled H V T t :=
    s.handle hv ktrx ktwz (by simp) (by simp) nt h.tr h.wt.rev rw
      (by simp [V]) (by simp [V]) (Or.inr ⟨a,by simp [T],ha⟩)
  have fr : Handled H V T r :=
    s.handle hv kyrw ktrx (by simp) (by simp) nr h.tr.rev h.rx tx
      (by simp [V]) (by simp [V]) (Or.inr ⟨a,by simp [T],ha.rev⟩)
  have fx : Handled H V T x :=
    s.handle hv kxyz ktrx (by simp) (by simp) nx h.xy h.rx.rev yr
      (by simp [V]) (by simp [V]) (Or.inl (by simp [T]))
  have fy : Handled H V T y :=
    s.handle hv kxyz kyrw (by simp) (by simp) ny h.yz h.xy.rev xz.symm
      (by simp [V]) (by simp [V]) (Or.inr ⟨b,by simp [T],hb⟩)
  have fz : Handled H V T z :=
    s.handle hv kxyz ktwz (by simp) (by simp) nz h.yz.rev h.zw yw
      (by simp [V]) (by simp [V]) (Or.inr ⟨b,by simp [T],hb.rev⟩)
  have fw : Handled H V T w :=
    s.handle hv kyrw ktwz (by simp) (by simp) nw h.wt h.zw.rev tz
      (by simp [V]) (by simp [V]) (Or.inl (by simp [T]))
  have hc : IsTransversal H T := by
    apply s.close h.xyz (show x ∈ _ by simp) (show x ∈ V by simp [V])
    intro i hi
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  refine (tau_le_card hc).trans ?_
  have h1 := Finset.card_insert_le x ({w,a,b} : Finset α)
  have h2 := Finset.card_insert_le w ({a,b} : Finset α)
  have h3 : ({a,b} : Finset α).card ≤ 2 := Finset.card_le_two
  unfold T
  omega

end PA757.Cycles
