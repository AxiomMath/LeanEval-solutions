module

public import LeanEval.Ore.Sporadic.E6Two.PermData
public import LeanEval.Ore.Sporadic.CertKit.Pack
public import LeanEval.Ore.Sporadic.E6Two.CheckAll

/-!
# Kernel checks relating the Schreier–Sims permutations to the `CertKit` data
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

open CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.E6Two CFSG.KC.Enum CFSG.KS CFSG.KS.Raw
  CFSG.KS.Raw.Orb

theorem sigL_lt : ∀ k : Fin 24, ∀ i : Fin 119, (sigL k.1).getD i.1 0 < 119 := by decide +kernel

theorem permA : ∀ i : Fin 119, (sigL 13).getD ((sigL 3).getD i.1 0) 0 = alphaL.getD i.1 0 := by
  decide +kernel

theorem permB : ∀ i : Fin 119, (sigL 11).getD ((sigL 16).getD i.1 0) 0 = betaL.getD i.1 0 := by
  decide +kernel

theorem permF : ∀ i : Fin 119, (sigL 0).getD ((sigL 15).getD ((sigL 6).getD ((sigL 22).getD i.1 0) 0) 0) 0
    = fL.getD i.1 0 := by
  decide +kernel

theorem pgA : ∀ x : Fin data.n, pg 7 (mask 7) data.CA x = alphaL.getD x.1 0 % data.n := by
  decide +kernel
theorem pgB : ∀ x : Fin data.n, pg 7 (mask 7) data.CB x = betaL.getD x.1 0 % data.n := by
  decide +kernel
theorem pgAi_lt : ∀ x : Fin data.n, pg 7 (mask 7) data.CAi x < data.n := by decide +kernel
theorem pgBi_lt : ∀ x : Fin data.n, pg 7 (mask 7) data.CBi x < data.n := by decide +kernel
theorem pgAi : ∀ x : Fin data.n, alphaL.getD (pg 7 (mask 7) data.CAi x) 0 = x.1 := by
  decide +kernel
theorem pgBi : ∀ x : Fin data.n, betaL.getD (pg 7 (mask 7) data.CBi x) 0 = x.1 := by
  decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pgF : ∀ x : Fin data.n,
    pg 7 (mask 7) (data.Eall.getD fNode (data.E.idC, data.E.idC)).1 x = fL.getD x.1 0 % data.n := by
  decide +kernel

end CFSG.LeanEval.Ore.E6Two
