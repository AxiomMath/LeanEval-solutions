module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_360
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_361
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_362
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_363
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_364
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_365
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_366
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_367
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_368
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_369
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_370
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_371
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_372
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_373
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_374
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_375
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_376
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_377
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_378
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_379
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_380
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_381
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_382
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_383
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_384
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_385
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_386
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_387
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_388
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_389
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_390
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_391
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_392
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_393
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_394
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_395
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_396
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_397
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_398
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_399

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g9 : ∀ p ∈ [(36888, 1), (36889, 165), (37054, 1), (37055, 171), (37226, 1), (37227, 161), (37388, 1), (37389, 6), (37395, 1), (37396, 20), (37416, 1), (37417, 266), (37683, 19), (37702, 1), (37703, 277), (37980, 272), (38252, 273), (38525, 267), (38792, 25), (38817, 1), (38818, 273), (39091, 276), (39367, 84), (39451, 1), (39452, 156), (39608, 1), (39609, 6), (39615, 1), (39616, 158), (39774, 1), (39775, 43), (39818, 1), (39819, 82), (39901, 1), (39902, 270), (40172, 154), (40326, 1), (40327, 13), (40340, 1), (40341, 74)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c360
  · exact C9dR_h0_0_c361
  · exact C9dR_h0_0_c362
  · exact C9dR_h0_0_c363
  · exact C9dR_h0_0_c364
  · exact C9dR_h0_0_c365
  · exact C9dR_h0_0_c366
  · exact C9dR_h0_0_c367
  · exact C9dR_h0_0_c368
  · exact C9dR_h0_0_c369
  · exact C9dR_h0_0_c370
  · exact C9dR_h0_0_c371
  · exact C9dR_h0_0_c372
  · exact C9dR_h0_0_c373
  · exact C9dR_h0_0_c374
  · exact C9dR_h0_0_c375
  · exact C9dR_h0_0_c376
  · exact C9dR_h0_0_c377
  · exact C9dR_h0_0_c378
  · exact C9dR_h0_0_c379
  · exact C9dR_h0_0_c380
  · exact C9dR_h0_0_c381
  · exact C9dR_h0_0_c382
  · exact C9dR_h0_0_c383
  · exact C9dR_h0_0_c384
  · exact C9dR_h0_0_c385
  · exact C9dR_h0_0_c386
  · exact C9dR_h0_0_c387
  · exact C9dR_h0_0_c388
  · exact C9dR_h0_0_c389
  · exact C9dR_h0_0_c390
  · exact C9dR_h0_0_c391
  · exact C9dR_h0_0_c392
  · exact C9dR_h0_0_c393
  · exact C9dR_h0_0_c394
  · exact C9dR_h0_0_c395
  · exact C9dR_h0_0_c396
  · exact C9dR_h0_0_c397
  · exact C9dR_h0_0_c398
  · exact C9dR_h0_0_c399

end CFSG.LeanEval.Ore.Fi24S
