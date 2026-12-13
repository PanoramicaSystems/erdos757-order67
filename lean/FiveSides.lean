import FiveReq
/- The five-mark failure below 129 forces both pairs to cross.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Four
namespace PA757.Review.Psi
variable {K R T H F A B C D W : sys} {d b : ℝ → ℕ} {e f g I X Y : link} {x y z u p q : ℝ} {M N : ℕ}

theorem FiveReq.list (r : FiveReq H b z e f) : PairList (FiveList z e f) := by
  have eq : ∀ p ∈ FiveList z e f, p.card = 1 → p = {z} := by
    intro p hp h1
    have e2 := r.he
    have f2 := r.hf
    simp only [FiveList,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> first | rfl | omega
  refine ⟨?_,fun p hp q hq hp' hq' => (eq p hp hp').trans (eq q hq hq').symm⟩
  intro p hp
  have := r.he
  have := r.hf
  simp only [FiveList,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · simp
  · exact Finset.card_pos.mp (by omega)
  · exact Finset.card_pos.mp (by omega)

theorem FiveReq.split (r : FiveReq H b z e f) (l : Light M N) (he : Prior M)
    (m : H.card + 2 < M) (n : H.card + 2 < N) (v : cost H b ≤ 172)
    (c : Connected H) (cf : ¬ CutFree H) : ∃ F, ThreeWay H b F := by
  refine l.five he r.a r.s r.lm r.used r.list r.free ?_ m n c cf r.w.ge ?_ v r.bad
  · intro p hp
    simp only [FiveList,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · simp
    · exact r.he.le
    · exact r.hf.le
  rw [FiveList,Finset.card_insert_of_notMem r.zother,Finset.card_pair r.ne]

theorem FiveReq.not_connected (r : FiveReq H b z e f) (l : Light M N) (he : Prior M)
    (m : H.card + 2 < M) (n : H.card + 2 < N) (v : cost H b ≤ 134) :
    ¬ Connected H := by
  intro c
  by_cases cf : CutFree H
  · have := he H r.a cf (by omega)
    rw [cost_eq,r.w] at v
    omega
  obtain ⟨F,g⟩ := r.split l he m n (by omega) c cf
  have := g.total
  omega

structure FiveSides (H A B : sys) (b : ℝ → ℕ) (z : ℝ) (e f : link) : Prop extends
  FiveReq H b z e f where
  sides : Sides H A B
  za : z ∈ verts A
  av : ∀ C ∈ comps H, AllAvail C

theorem FiveReq.parts (r : FiveReq H b z e f) (he : Prior M) (m : H.card < M)
    (v : cost H b ≤ 172) (nt : ¬ Connected H) : ∃ A B, FiveSides H A B b z e f := by
  obtain ⟨A,B,ab,za⟩ := two_sides r.a.inA r.s r.w.le nt r.hz
  refine ⟨A,B,r,ab,za,?_⟩
  intro C hc
  have := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
  exact he.avail (r.a.component hc) (r.s.component hc) (by omega)
    (by rw [cost_restrict]; exact (he.budget r.a r.s m hc).trans (v.trans (by decide)))

def Spans (A B : sys) (e : link) := ∃ x ∈ verts A, ∃ y ∈ verts B, e = {x,y}

namespace FiveSides
variable (r : FiveSides H A B b z e f)
include r

theorem swap : FiveSides H A B b z f e := ⟨r.toFiveReq.rev,r.sides,r.za,r.av⟩

theorem onA (hx : x ∈ e) (hy : y ∈ f) (hy' : y ∈ verts B) : Incomp A z x := by
  by_contra v
  have g := r.sides.meet (pair_meet (Finset.mem_singleton_self z) hx v)
    (meet_one (r.av _ r.sides.hb _ hy') hy)
  apply r.bad
  apply demand_mono g
  intro p hp
  simpa only [FiveList,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc] using hp

theorem onB (hx : x ∈ e) (hy : y ∈ f) : Incomp B x y := by
  by_contra v
  have g := r.sides.meet (meet_one (r.av _ r.sides.ha _ r.za) (Finset.mem_singleton_self z))
    (pair_meet hx hy v)
  apply r.bad
  apply demand_mono g
  intro p hp
  simpa only [FiveList,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_assoc] using hp

theorem serve (l : Light M N) (he : Prior M) (m : H.card + 2 < M) (n : H.card + 2 < N)
    (v : cost H b ≤ 128) (hc : C ∈ comps H) (hx : x ∈ verts C) (bx : 0 < b x)
    (sub : e ⊆ verts C) (bad : ∀ p ∈ e, Incomp C x p) : False := by
  obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp r.he
  have hp : p ∈ e := by rw [eq]; simp
  have hq : q ∈ e := by rw [eq]; simp
  have low : ∀ t ∈ verts C, 0 < b t → deg C t ≤ 2 := by
    intro t ht bt
    rw [component_deg hc ht]
    exact r.lm _ (verts_mono (isClosedIn_of_mem_comps hc).1 ht) bt
  have av := r.av C hc x hx
  have fork : Fork C x p q := by
    refine ⟨hx,sub hp,sub hq,low _ hx bx,low _ (sub hp) (r.mark hp),low _ (sub hq) (r.mark hq),
      av.ne_of_incomp (bad _ hp),av.ne_of_incomp (bad _ hq),pq,?_,bad _ hp,bad _ hq⟩
    intro h
    obtain ⟨hn,g,hg,hp',hq'⟩ := adj_iff_incident.mp h
    exact r.free e (by simp [FiveList]) r.he p hp q hq (adj_iff_incident.mpr
      ⟨hn,g,(isClosedIn_of_mem_comps hc).1 hg,hp',hq'⟩)
  have := Finset.card_le_card (isClosedIn_of_mem_comps hc).1
  refine l.marked he (r.a.component hc) (connected_component r.a.inA hc)
    (r.s.component hc) (by omega) (by omega) ?_ ?_ ?_ ?_ fork
  · rw [cost_restrict]; exact (he.budget r.a r.s (by omega) hc).trans v
  · rwa [restrictMarks_apply hx]
  · rw [restrictMarks_apply (sub hp)]; exact r.mark hp
  rw [restrictMarks_apply (sub hq)];exact r.mark hq

theorem hitsB (l : Light M N) (he : Prior M) (m : H.card + 2 < M) (n : H.card + 2 < N)
    (v : cost H b ≤ 128) : ∃ x ∈ e, x ∈ verts B := by
  by_contra! no
  have sub : e ⊆ verts A := fun p hp => (r.sides.either (r.sub hp)).resolve_right (no p hp)
  have hb := weight_ge r.s r.sides.hb
  have h := r.sides.w b
  rw [r.w] at h
  have cnt := r.count r.sides.sub
  rw [Finset.inter_eq_right.mpr sub,Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr r.za),
    r.he,Finset.card_singleton] at cnt
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < f.card by rw [r.hf]; decide)
  have hy' : y ∉ verts A := fun hh => by
    have hh := Finset.card_pos.mpr (show (verts A ∩ f).Nonempty from ⟨y,Finset.mem_inter.mpr ⟨hh,hy⟩⟩)
    omega
  have yb := (r.sides.either (r.toFiveReq.rev.sub hy)).resolve_left hy'
  exact r.serve l he m n v r.sides.ha r.za r.pos sub (fun _ hp => r.onA hp hy yb)

theorem spans (l : Light M N) (he : Prior M) (m : H.card + 2 < M) (n : H.card + 2 < N)
    (v : cost H b ≤ 128) : Spans A B e := by
  obtain ⟨x,hx,xb⟩ := r.hitsB l he m n v
  obtain ⟨y,hy,yb⟩ := r.swap.hitsB l he m n v
  have ex : ∃ w ∈ e, e = {x,w} := by
    obtain ⟨p,q,_,eq⟩ := Finset.card_eq_two.mp r.he
    rw [eq] at hx ⊢
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨q,by simp,rfl⟩
    rw [Finset.mem_singleton.mp hx]
    exact ⟨p,by simp,Finset.pair_comm _ _⟩
  obtain ⟨w,hw,eq⟩ := ex
  by_cases wa : w ∈ verts A
  · exact ⟨w,wa,x,xb,eq.trans (Finset.pair_comm _ _)⟩
  have sub : e ⊆ verts B := by
    rw [eq];exact pair_subset xb ((r.sides.either (r.sub hw)).resolve_left wa)
  exact (r.serve l he m n v r.sides.hb yb (r.swap.mark hy) sub
    (fun _ h => (r.onB h hy).symm)).elim
end FiveSides

#print axioms FiveSides.spans
end PA757.Review.Psi
