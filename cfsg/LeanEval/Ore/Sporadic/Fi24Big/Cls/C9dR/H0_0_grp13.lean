module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_520
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_521
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_522
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_523
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_524
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_525
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_526
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_527
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_528
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_529
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_530
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_531
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_532
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_533
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_534
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_535
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_536
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_537
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_538
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_539
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_540
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_541
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_542
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_543
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_544
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_545
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_546
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_547
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_548
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_549
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_550
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_551
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_552
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_553
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_554
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_555
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_556
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_557
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_558
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_559

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g13 : ∀ p ∈ [(52028, 112), (52140, 1), (52141, 175), (52316, 1), (52317, 214), (52531, 1), (52532, 16), (52548, 1), (52549, 91), (52640, 1), (52641, 16), (52657, 1), (52658, 157), (52815, 1), (52816, 42), (52858, 1), (52859, 262), (53121, 272), (53393, 274), (53667, 269), (53936, 274), (54210, 90), (54300, 1), (54301, 273), (54574, 173), (54747, 1), (54748, 1), (54749, 84), (54833, 1), (54834, 203), (55037, 1), (55038, 90), (55128, 1), (55129, 64), (55193, 1), (55194, 1), (55195, 1), (55196, 1), (55197, 1), (55198, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c520
  · exact C9dR_h0_0_c521
  · exact C9dR_h0_0_c522
  · exact C9dR_h0_0_c523
  · exact C9dR_h0_0_c524
  · exact C9dR_h0_0_c525
  · exact C9dR_h0_0_c526
  · exact C9dR_h0_0_c527
  · exact C9dR_h0_0_c528
  · exact C9dR_h0_0_c529
  · exact C9dR_h0_0_c530
  · exact C9dR_h0_0_c531
  · exact C9dR_h0_0_c532
  · exact C9dR_h0_0_c533
  · exact C9dR_h0_0_c534
  · exact C9dR_h0_0_c535
  · exact C9dR_h0_0_c536
  · exact C9dR_h0_0_c537
  · exact C9dR_h0_0_c538
  · exact C9dR_h0_0_c539
  · exact C9dR_h0_0_c540
  · exact C9dR_h0_0_c541
  · exact C9dR_h0_0_c542
  · exact C9dR_h0_0_c543
  · exact C9dR_h0_0_c544
  · exact C9dR_h0_0_c545
  · exact C9dR_h0_0_c546
  · exact C9dR_h0_0_c547
  · exact C9dR_h0_0_c548
  · exact C9dR_h0_0_c549
  · exact C9dR_h0_0_c550
  · exact C9dR_h0_0_c551
  · exact C9dR_h0_0_c552
  · exact C9dR_h0_0_c553
  · exact C9dR_h0_0_c554
  · exact C9dR_h0_0_c555
  · exact C9dR_h0_0_c556
  · exact C9dR_h0_0_c557
  · exact C9dR_h0_0_c558
  · exact C9dR_h0_0_c559

end CFSG.LeanEval.Ore.Fi24S
