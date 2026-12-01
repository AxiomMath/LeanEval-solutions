module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_401
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_402
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_403
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_404
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_405
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_406
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_407
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_408
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_409
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_410
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_411
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_412
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_413
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_414
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_415
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_416
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_417
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_418
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_419
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_420
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_421
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_422
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_423
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_424
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_425
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_426
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_427
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_428
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_429
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_430
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_431
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_432
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_433
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_434
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_435
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_436
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_437
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_438
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_439

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g10 : ∀ p ∈ [(40415, 1), (40416, 278), (40694, 276), (40970, 272), (41242, 180), (41422, 1), (41423, 20), (41443, 1), (41444, 275), (41719, 62), (41781, 1), (41782, 45), (41827, 1), (41828, 2), (41830, 1), (41831, 39), (41870, 1), (41871, 15), (41886, 1), (41887, 77), (41964, 1), (41965, 131), (42096, 1), (42097, 85), (42182, 1), (42183, 268), (42451, 272), (42723, 76), (42799, 1), (42800, 273), (43073, 276), (43349, 73), (43422, 1), (43423, 41), (43464, 1), (43465, 267), (43732, 271), (44003, 268), (44271, 267), (44538, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c400
  · exact C9dR_h0_0_c401
  · exact C9dR_h0_0_c402
  · exact C9dR_h0_0_c403
  · exact C9dR_h0_0_c404
  · exact C9dR_h0_0_c405
  · exact C9dR_h0_0_c406
  · exact C9dR_h0_0_c407
  · exact C9dR_h0_0_c408
  · exact C9dR_h0_0_c409
  · exact C9dR_h0_0_c410
  · exact C9dR_h0_0_c411
  · exact C9dR_h0_0_c412
  · exact C9dR_h0_0_c413
  · exact C9dR_h0_0_c414
  · exact C9dR_h0_0_c415
  · exact C9dR_h0_0_c416
  · exact C9dR_h0_0_c417
  · exact C9dR_h0_0_c418
  · exact C9dR_h0_0_c419
  · exact C9dR_h0_0_c420
  · exact C9dR_h0_0_c421
  · exact C9dR_h0_0_c422
  · exact C9dR_h0_0_c423
  · exact C9dR_h0_0_c424
  · exact C9dR_h0_0_c425
  · exact C9dR_h0_0_c426
  · exact C9dR_h0_0_c427
  · exact C9dR_h0_0_c428
  · exact C9dR_h0_0_c429
  · exact C9dR_h0_0_c430
  · exact C9dR_h0_0_c431
  · exact C9dR_h0_0_c432
  · exact C9dR_h0_0_c433
  · exact C9dR_h0_0_c434
  · exact C9dR_h0_0_c435
  · exact C9dR_h0_0_c436
  · exact C9dR_h0_0_c437
  · exact C9dR_h0_0_c438
  · exact C9dR_h0_0_c439

end CFSG.LeanEval.Ore.Fi24S
