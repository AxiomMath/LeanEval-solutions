module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_560
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_561
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_562
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_563
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_564
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_565
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_566
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_567
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_568
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_569
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_570
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_571
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_572
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_573
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_574
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_575
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_576
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_577
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_578
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_579
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_580
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_581
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_582
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_583
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_584
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_585
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_586
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_587
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_588
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_589
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_590
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_591
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_592
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_593
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_594
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_595
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_596
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_597
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_598
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_599

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g14 : ∀ p ∈ [(55199, 1), (55200, 1), (55201, 128), (55329, 1), (55330, 1), (55331, 1), (55332, 11), (55343, 1), (55344, 5), (55349, 1), (55350, 274), (55624, 79), (55703, 1), (55704, 272), (55976, 275), (56251, 190), (56441, 1), (56442, 84), (56526, 1), (56527, 267), (56794, 273), (57067, 86), (57153, 1), (57154, 85), (57239, 1), (57240, 275), (57515, 94), (57609, 1), (57610, 276), (57886, 271), (58157, 272), (58429, 275), (58704, 274), (58978, 267), (59245, 276), (59521, 247), (59768, 1), (59769, 237), (60006, 1), (60007, 274)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c560
  · exact C9dR_h0_0_c561
  · exact C9dR_h0_0_c562
  · exact C9dR_h0_0_c563
  · exact C9dR_h0_0_c564
  · exact C9dR_h0_0_c565
  · exact C9dR_h0_0_c566
  · exact C9dR_h0_0_c567
  · exact C9dR_h0_0_c568
  · exact C9dR_h0_0_c569
  · exact C9dR_h0_0_c570
  · exact C9dR_h0_0_c571
  · exact C9dR_h0_0_c572
  · exact C9dR_h0_0_c573
  · exact C9dR_h0_0_c574
  · exact C9dR_h0_0_c575
  · exact C9dR_h0_0_c576
  · exact C9dR_h0_0_c577
  · exact C9dR_h0_0_c578
  · exact C9dR_h0_0_c579
  · exact C9dR_h0_0_c580
  · exact C9dR_h0_0_c581
  · exact C9dR_h0_0_c582
  · exact C9dR_h0_0_c583
  · exact C9dR_h0_0_c584
  · exact C9dR_h0_0_c585
  · exact C9dR_h0_0_c586
  · exact C9dR_h0_0_c587
  · exact C9dR_h0_0_c588
  · exact C9dR_h0_0_c589
  · exact C9dR_h0_0_c590
  · exact C9dR_h0_0_c591
  · exact C9dR_h0_0_c592
  · exact C9dR_h0_0_c593
  · exact C9dR_h0_0_c594
  · exact C9dR_h0_0_c595
  · exact C9dR_h0_0_c596
  · exact C9dR_h0_0_c597
  · exact C9dR_h0_0_c598
  · exact C9dR_h0_0_c599

end CFSG.LeanEval.Ore.Fi24S
