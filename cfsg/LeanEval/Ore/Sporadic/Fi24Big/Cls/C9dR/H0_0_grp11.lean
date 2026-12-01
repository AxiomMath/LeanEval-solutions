module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_440
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_441
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_442
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_443
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_444
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_445
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_446
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_447
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_448
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_449
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_450
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_451
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_452
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_453
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_454
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_455
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_456
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_457
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_458
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_459
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_460
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_461
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_462
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_463
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_464
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_465
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_466
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_467
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_468
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_469
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_470
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_471
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_472
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_473
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_474
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_475
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_476
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_477
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_478
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_479

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g11 : ∀ p ∈ [(44539, 270), (44809, 268), (45077, 274), (45351, 271), (45622, 273), (45895, 271), (46166, 270), (46436, 169), (46605, 1), (46606, 56), (46662, 1), (46663, 274), (46937, 73), (47010, 1), (47011, 49), (47060, 1), (47061, 276), (47337, 135), (47472, 1), (47473, 18), (47491, 1), (47492, 13), (47505, 1), (47506, 96), (47602, 1), (47603, 69), (47672, 1), (47673, 7), (47680, 1), (47681, 273), (47954, 272), (48226, 109), (48335, 1), (48336, 173), (48509, 1), (48510, 96), (48606, 1), (48607, 268), (48875, 269), (49144, 192)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c440
  · exact C9dR_h0_0_c441
  · exact C9dR_h0_0_c442
  · exact C9dR_h0_0_c443
  · exact C9dR_h0_0_c444
  · exact C9dR_h0_0_c445
  · exact C9dR_h0_0_c446
  · exact C9dR_h0_0_c447
  · exact C9dR_h0_0_c448
  · exact C9dR_h0_0_c449
  · exact C9dR_h0_0_c450
  · exact C9dR_h0_0_c451
  · exact C9dR_h0_0_c452
  · exact C9dR_h0_0_c453
  · exact C9dR_h0_0_c454
  · exact C9dR_h0_0_c455
  · exact C9dR_h0_0_c456
  · exact C9dR_h0_0_c457
  · exact C9dR_h0_0_c458
  · exact C9dR_h0_0_c459
  · exact C9dR_h0_0_c460
  · exact C9dR_h0_0_c461
  · exact C9dR_h0_0_c462
  · exact C9dR_h0_0_c463
  · exact C9dR_h0_0_c464
  · exact C9dR_h0_0_c465
  · exact C9dR_h0_0_c466
  · exact C9dR_h0_0_c467
  · exact C9dR_h0_0_c468
  · exact C9dR_h0_0_c469
  · exact C9dR_h0_0_c470
  · exact C9dR_h0_0_c471
  · exact C9dR_h0_0_c472
  · exact C9dR_h0_0_c473
  · exact C9dR_h0_0_c474
  · exact C9dR_h0_0_c475
  · exact C9dR_h0_0_c476
  · exact C9dR_h0_0_c477
  · exact C9dR_h0_0_c478
  · exact C9dR_h0_0_c479

end CFSG.LeanEval.Ore.Fi24S
