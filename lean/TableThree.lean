import GivenPair
/- The local obstruction and PQR are discharged by the same checking theorem.
   Ada Folio & Andre N., Pan Arabica Systems. -/
open E757 PA757.Review.Psi
namespace PA757.Review.Tables
variable {H K A B : sys} {G J₀ L D : Grid} {f g : ℕ → ℝ} {n t i j k m : ℕ}
  {x y z : ℝ} {e r w : Row} {T u v : link}

def TrioOK (H : sys) := ∀ D b, ¬ Trio H D b

theorem reviewed.local_ok (c : Chart H G n f) (m : G.length = H.card)
    (b : book n t G w) (s : t ≤ tau H) (len : n ≤ w.length) (test : reviewed n G true w []) :
    TrioOK H := by
  intro D marks q
  obtain ⟨u,v,r,uv,ur,vr,eq⟩ := Finset.card_eq_three.mp q.count
  have hu : u ∈ D := by simp [eq]
  have hv : v ∈ D := by simp [eq]
  have hr : r ∈ D := by simp [eq]
  have pair {p : link} (hp : p ∈ D) : Given H true p := by
    refine ⟨q.pair _ hp,(edge_subset_verts hp).trans q.used.onVerts,q.free _ hp (q.pair _ hp),?_⟩
    intro x hx _
    have hh := mem_verts_of_mem hp hx
    exact q.lm _ (q.used.onVerts hh) (mark_of q.used hh)
  obtain ⟨x,y,ne,xy⟩ := Finset.card_eq_two.mp (q.pair _ hr)
  have xr : x ∈ r := by simp [xy]
  have yr : y ∈ r := by simp [xy]
  have d1 := Finset.disjoint_left.mp (q.dis _ hr _ hu ur.symm)
  have d2 := Finset.disjoint_left.mp (q.dis _ hr _ hv vr.symm)
  apply q.bad
  rw [eq,xy]
  exact reviewed.solve c m b s len test (pair hu) (pair hv) (q.dis _ hu _ hv uv)
    (.inl rfl) ((pair hr).sub xr) ((pair hr).sub yr) ne ((pair hr).select x xr)
    ((pair hr).select y yr) (d1 xr) (d2 xr) (d1 yr) (d2 yr)

theorem given_of_spoke (lin : IsL3 K) (sub : H ⊆ K) (fresh : x ∉ verts H)
    (he : insert x u ∈ K) (size : u.card = 2) (live : u ⊆ verts H) :
    Given H false u := by
  refine ⟨size,live,?_,fun _ _ h => by contradiction⟩
  intro p hp q hq adj
  obtain ⟨pq,E,hE,pE,qE⟩ := adj_iff_incident.mp adj
  have eq := eq_of_two_common lin (sub hE) he pq pE qE
    (Finset.mem_insert_of_mem hp) (Finset.mem_insert_of_mem hq)
  exact fresh (mem_verts_of_mem hE (by rw [eq];simp))

theorem reviewed.pqr {log : Grid} (c : Chart H G n f) (m : G.length = H.card)
    (b : book n t G w) (s : t ≤ tau H) (len : n ≤ w.length) (test : reviewed n G false w log) :
    PQR H := by
  intro x e r p q fresh he hr le lr hp hq pq d pe pr qe qr adm
  have sub : H ⊆ insert (insert x e) (insert (insert x r) H) :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  exact reviewed.solve c m b s len test
    (given_of_spoke adm.ha.1 sub fresh (by simp) he le)
    (given_of_spoke adm.ha.1 sub fresh (by simp) hr lr) d (.inr ⟨x,fresh,adm⟩)
    hp hq pq (fun h => by contradiction) (fun h => by contradiction) pe pr qe qr

#print axioms reviewed.local_ok
#print axioms reviewed.pqr
end PA757.Review.Tables
