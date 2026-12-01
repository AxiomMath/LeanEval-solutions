module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_480
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_481
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_482
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_483
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_484
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_485
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_486
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_487
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_488
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_489
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_490
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_491
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_492
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_493
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_494
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_495
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_496
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_497
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_498
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_499
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_500
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_501
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_502
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_503
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_504
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_505
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_506
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_507
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_508
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_509
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_510
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_511
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_512
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_513
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_514
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_515
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_516
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_517
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_518
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_519

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g12 : ∀ p ∈ [(49336, 1), (49337, 222), (49559, 1), (49560, 10), (49570, 1), (49571, 186), (49757, 1), (49758, 65), (49823, 1), (49824, 157), (49981, 1), (49982, 270), (50252, 217), (50469, 1), (50470, 274), (50744, 62), (50806, 1), (50807, 271), (51078, 263), (51341, 1), (51342, 266), (51608, 124), (51732, 1), (51733, 4), (51737, 1), (51738, 17), (51755, 1), (51756, 1), (51757, 1), (51758, 1), (51759, 1), (51760, 1), (51761, 1), (51762, 1), (51763, 205), (51968, 1), (51969, 5), (51974, 1), (51975, 52), (52027, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c480
  · exact C9dR_h0_0_c481
  · exact C9dR_h0_0_c482
  · exact C9dR_h0_0_c483
  · exact C9dR_h0_0_c484
  · exact C9dR_h0_0_c485
  · exact C9dR_h0_0_c486
  · exact C9dR_h0_0_c487
  · exact C9dR_h0_0_c488
  · exact C9dR_h0_0_c489
  · exact C9dR_h0_0_c490
  · exact C9dR_h0_0_c491
  · exact C9dR_h0_0_c492
  · exact C9dR_h0_0_c493
  · exact C9dR_h0_0_c494
  · exact C9dR_h0_0_c495
  · exact C9dR_h0_0_c496
  · exact C9dR_h0_0_c497
  · exact C9dR_h0_0_c498
  · exact C9dR_h0_0_c499
  · exact C9dR_h0_0_c500
  · exact C9dR_h0_0_c501
  · exact C9dR_h0_0_c502
  · exact C9dR_h0_0_c503
  · exact C9dR_h0_0_c504
  · exact C9dR_h0_0_c505
  · exact C9dR_h0_0_c506
  · exact C9dR_h0_0_c507
  · exact C9dR_h0_0_c508
  · exact C9dR_h0_0_c509
  · exact C9dR_h0_0_c510
  · exact C9dR_h0_0_c511
  · exact C9dR_h0_0_c512
  · exact C9dR_h0_0_c513
  · exact C9dR_h0_0_c514
  · exact C9dR_h0_0_c515
  · exact C9dR_h0_0_c516
  · exact C9dR_h0_0_c517
  · exact C9dR_h0_0_c518
  · exact C9dR_h0_0_c519

end CFSG.LeanEval.Ore.Fi24S
