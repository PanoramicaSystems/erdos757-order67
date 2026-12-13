import TriCount
/- Three pieces and the one-unit saving for a former cubic vertex.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

def UniqueLeaf (C : sys) := ∀ x, deg C x = 1 → ∀ y, Eligible C y → y = x

theorem Narrow.joint {k : ℕ} (h : Narrow K (verts K \ verts F) k)
    (p : Pack K X) :
    X.card ≤ (∑ C ∈ comps F, (X ∩ verts C).card) + k := by
  have hs : X ∩ verts F ⊆ (comps F).biUnion (fun C => X ∩ verts C) := by
    intro x hx
    obtain ⟨hX,hF⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨compOf F x,mem_comps.mpr ⟨x,hF,rfl⟩,
      Finset.mem_inter.mpr ⟨hX,mem_verts_compOf hF⟩⟩
  have hd : X \ verts F ⊆ X ∩ (verts K \ verts F) := by
    intro x hx
    obtain ⟨hX,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨hX,Finset.mem_sdiff.mpr ⟨p.sub hX,hn⟩⟩
  have hh := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have := (Finset.card_le_card hd).trans (h X p)
  have := Finset.card_sdiff_add_card_inter X (verts F)
  omega

theorem Narrow.save_one (h : Narrow K (verts K \ verts F) 1)
    (sub : F ⊆ K) (du : deg F u = 1) (hu : deg K u = 3)
    (unique : ∀ C ∈ comps F, UniqueLeaf C) :
    J K ≤ ∑ C ∈ comps F, J C := by
  have hv : u ∈ verts F := mem_verts_of_deg_pos (by omega)
  let A := compOf F u
  have ha : A ∈ comps F := mem_comps.mpr ⟨u,hv,rfl⟩
  have da : deg A u = 1 := (component_deg ha (mem_verts_compOf hv)).trans du
  obtain ⟨X,p,hx⟩ := best K
  have small := h.joint p
  have bound : (∑ C ∈ comps F, (X ∩ verts C).card) < ∑ C ∈ comps F, J C := by
    apply Finset.sum_lt_sum (fun C hc => (p.restrict ((isClosedIn_of_mem_comps hc).1.trans sub)).le)
    refine ⟨A,ha,?_⟩
    have eq : X ∩ verts A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨ht,hv⟩ := Finset.mem_inter.mp hx
      have eq := unique _ ha u da x
        ((p.yes _ ht).restrict ((isClosedIn_of_mem_comps ha).1.trans sub) hv)
      have lo := (p.yes _ ht).low
      rw [eq] at lo
      omega
    simp only [eq,Finset.card_empty]
    exact (Eligible.leaf da).one
  omega

theorem BadPair.has (h : BadPair C b) (low : LowMarks F b) (hc : C ∈ comps F) : HasPair C := by
  obtain ⟨x,hx,y,hy,bx,by',ip⟩ := h
  have sub := (isClosedIn_of_mem_comps hc).1
  exact ⟨x,hx,y,hy,(deg_mono sub x).trans (low _ (verts_mono sub hx) bx),
    (deg_mono sub y).trans (low _ (verts_mono sub hy) by'),ip⟩

structure Ternary (K F : sys) : Prop where
  a : Allowed F
  three : (comps F).card = 3
  c : ∀ C ∈ comps F, CutFree C
  bad : ∀ C ∈ comps F, HasPair C
  pay : ∀ C ∈ comps F, 25 ≤ val C
  price : (∑ C ∈ comps F, val C) ≤ val K + 38
  size : F.card + 6 = K.card
  drop : tau F + 2 = tau K
  gone : (verts F).card + 4 = (verts K).card
  loss : J K ≤ (∑ C ∈ comps F, J C) + 1
  save : (∀ C ∈ comps F, UniqueLeaf C) → J K ≤ ∑ C ∈ comps F, J C

theorem TriFail.large (h : TriFail T F D W b u) (l : Light M N) (m : T.card ≤ M) (n : T.card < N)
    (s : Post K T D b u) (many : W.card ≠ 2) : Ternary K F := by
  obtain ⟨h4,h3,hw,sz⟩ := (h.count l m n).resolve_left many
  have heq : marks F W (remark T F b) ≤ size W := by omega
  have pos : (touched F W).Nonempty := Finset.card_pos.mp h.r.one
  have ht := (covers_joins h.sp h.c h.hj s.used h.sub pos heq).2
  have hx := covers_all s.a.inA h.sp h.c h.hj s.used h.sub pos heq
  rw [ht] at h3
  rw [s.w,hw] at hx
  have h1 : (T \ F).card = 1 := by omega
  have bad : ∀ C ∈ comps F, BadPair C (remark T F b) := by
    have cap := h.r.short
    rw [Short,ht,h4,show 4 = (comps F).card + 1 by omega] at cap
    exact fun C hc => cap_one (Nat.le_of_lt_succ cap) hc
  have a := s.a.mono h.sp.sub
  have sub := h.sp.sub.trans s.sub
  have cl := s.close
  rw [← h.sp.verts_eq] at cl
  refine ⟨a,h3,h.sp.free,fun _ hc => (bad _ hc).has h.r.low hc,
    fun _ hc => h.r.pcs.pay _ hc (bad _ hc),?_,?_,by rw [h.sp.tau_eq,s.drop],
    by rw [h.sp.verts_eq,s.gone],?_,cl.save_one sub h.du s.high⟩
  · have := (cost_split s.a.inA h.sp).trans s.price
    have bill := h.r.pcs.sum_val
    rw [h.sp.weight_eq s.a.inA,s.w,h1,h3] at bill
    omega
  · have := s.small
    have := Finset.card_sdiff_add_card_eq_card h.sp.sub
    omega
  have loss := cl.any_loss sub
  simp only [Finset.sdiff_self,Finset.card_empty,add_zero] at loss
  exact loss.trans (Nat.add_le_add_right (J_components a.inA) _)

#print axioms TriFail.large
end PA757.Review.Psi
