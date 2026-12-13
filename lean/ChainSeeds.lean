module

public import ChainStep

/-!
Pan Arabica Systems. Private research formalization, 2026-12-12 UTC.
The seeds of size 5 and larger are subsets of the 14-point example of
Ma and Tang. The statements use only concrete integer arithmetic.
-/

@[expose] public section

open Erdos757EightFifteenths
namespace PA757.Chain

open FiniteCheck

set_option maxHeartbeats 32000000 in
theorem cap2 (x0 x1 : Bool) :
    x0.toNat + x1.toNat ≤ 1 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base2 : Seed [0,1] 0 1 2 1 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap2 (f 0) (f 1)
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap3 (x0 x1 x2 : Bool)
    (h1 : allowed3 x0 x1 x2) :
    x0.toNat + x1.toNat + x2.toNat ≤ 1 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base3 : Seed [0,1,2] 0 1 3 1 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap3 (f 0) (f 1) (f 2)
      (_hf 0 1 2 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap4 (x0 x1 x2 x3 : Bool)
    (h1 : allowed3 x0 x1 x2) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat ≤ 2 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base4 : Seed [0,1,2,5] 0 1 4 2 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap4 (f 0) (f 1) (f 2) (f 5)
      (_hf 0 1 2 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap5 (x0 x1 x2 x3 x4 : Bool)
    (h1 : allowed3 x0 x1 x4) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat ≤ 3 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base5 : Seed [0,136,200,243,272] 0 136 5 3 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap5 (f 0) (f 136) (f 200) (f 243) (f 272)
      (_hf 0 136 272 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap6 (x0 x1 x2 x3 x4 x5 : Bool)
    (h1 : allowed3 x0 x1 x4) (h2 : allowed3 x2 x3 x5) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat +
    x5.toNat ≤ 3 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base6 : Seed [0,136,200,243,272,286] 0 136 6 3 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap6 (f 0) (f 136) (f 200) (f 243) (f 272) (f 286)
      (_hf 0 136 272 (by decide) (by decide))
      (_hf 200 243 286 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap7 (x0 x1 x2 x3 x4 x5 x6 : Bool)
    (h1 : allowed3 x0 x1 x6) (h2 : allowed3 x3 x4 x5) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat +
    x5.toNat + x6.toNat ≤ 4 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base7 : Seed [0,136,200,243,246,249,272] 0 136 7 4 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap7 (f 0) (f 136) (f 200) (f 243) (f 246) (f 249) (f 272)
      (_hf 0 136 272 (by decide) (by decide))
      (_hf 243 246 249 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap8 (x0 x1 x2 x3 x4 x5 x6 x7 : Bool)
    (h1 : allowed3 x0 x1 x3) (h2 : allowed3 x0 x2 x4)
    (h3 : allowed3 x0 x5 x7) (h4 : allowed3 x1 x6 x7)
    (h5 : allowed3 x3 x4 x5) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat +
    x5.toNat + x6.toNat + x7.toNat ≤ 4 + (x0 || x2).toNat := by
  decide +revert +kernel

theorem base8 : Seed [0,136,200,272,400,528,596,1056] 0 200 8 4 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap8 (f 0) (f 136) (f 200) (f 272) (f 400) (f 528) (f 596)
      (f 1056)
      (_hf 0 136 272 (by decide) (by decide))
      (_hf 0 200 400 (by decide) (by decide))
      (_hf 0 528 1056 (by decide) (by decide))
      (_hf 136 596 1056 (by decide) (by decide))
      (_hf 272 400 528 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool)
    (h1 : allowed3 x0 x1 x6) (h2 : allowed3 x2 x3 x7)
    (h3 : allowed3 x2 x5 x8) (h4 : allowed3 x3 x4 x5)
    (h5 : allowed3 x4 x6 x8) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat +
    x5.toNat + x6.toNat + x7.toNat + x8.toNat ≤ 5 + (x0 || x1).toNat := by
  decide +revert +kernel

theorem base9 : Seed [0,136,200,243,246,249,272,286,298] 0 136 9 5 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap9 (f 0) (f 136) (f 200) (f 243) (f 246) (f 249) (f 272)
      (f 286) (f 298)
      (_hf 0 136 272 (by decide) (by decide))
      (_hf 200 243 286 (by decide) (by decide))
      (_hf 200 249 298 (by decide) (by decide))
      (_hf 243 246 249 (by decide) (by decide))
      (_hf 246 272 298 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

set_option maxHeartbeats 32000000 in
theorem cap10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool)
    (h1 : allowed3 x0 x1 x4) (h2 : allowed3 x0 x2 x6)
    (h3 : allowed3 x0 x5 x8) (h4 : allowed3 x0 x7 x9)
    (h5 : allowed3 x1 x8 x9) (h6 : allowed3 x2 x3 x5)
    (h7 : allowed3 x4 x6 x7) :
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat +
    x5.toNat + x6.toNat + x7.toNat + x8.toNat + x9.toNat ≤ 5 + (x2 || x3).toNat := by
  decide +revert +kernel

theorem base10 : Seed [0,136,200,249,272,298,400,528,596,1056] 200 49 10 5 where
  distinct := by decide +kernel
  good := by decide +kernel
  size := rfl
  left := by decide
  right := by decide
  pos := by decide
  unit := by decide +kernel
  bound f _hf := by
    have h := cap10 (f 0) (f 136) (f 200) (f 249) (f 272) (f 298) (f 400)
      (f 528) (f 596) (f 1056)
      (_hf 0 136 272 (by decide) (by decide))
      (_hf 0 200 400 (by decide) (by decide))
      (_hf 0 298 596 (by decide) (by decide))
      (_hf 0 528 1056 (by decide) (by decide))
      (_hf 136 596 1056 (by decide) (by decide))
      (_hf 200 249 298 (by decide) (by decide))
      (_hf 272 400 528 (by decide) (by decide))
    simpa only [occupancy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc] using h

end PA757.Chain
