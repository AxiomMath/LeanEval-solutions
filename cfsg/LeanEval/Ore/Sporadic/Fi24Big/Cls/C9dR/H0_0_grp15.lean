module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_600
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_601
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_602
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_603
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_604
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_605
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_606
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_607
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_608
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_609
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_610
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_611
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_612
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_613
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_614
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_615
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_616
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_617
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_618
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_619
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_620
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_621
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_622
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_623
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_624
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_625
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_626
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_627
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_628
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_629
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_630
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_631
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_632
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_633
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_634
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_635
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_636
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_637
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_638
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_639

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g15 : ∀ p ∈ [(60281, 270), (60551, 276), (60827, 272), (61099, 103), (61202, 1), (61203, 272), (61475, 272), (61747, 275), (62022, 272), (62294, 272), (62566, 270), (62836, 83), (62919, 1), (62920, 273), (63193, 87), (63280, 1), (63281, 276), (63557, 273), (63830, 274), (64104, 214), (64318, 1), (64319, 130), (64449, 1), (64450, 9), (64459, 1), (64460, 269), (64729, 22), (64751, 1), (64752, 277), (65029, 273), (65302, 273), (65575, 272), (65847, 272), (66119, 278), (66397, 278), (66675, 277), (66952, 273), (67225, 270), (67495, 275), (67770, 58)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c600
  · exact C9dR_h0_0_c601
  · exact C9dR_h0_0_c602
  · exact C9dR_h0_0_c603
  · exact C9dR_h0_0_c604
  · exact C9dR_h0_0_c605
  · exact C9dR_h0_0_c606
  · exact C9dR_h0_0_c607
  · exact C9dR_h0_0_c608
  · exact C9dR_h0_0_c609
  · exact C9dR_h0_0_c610
  · exact C9dR_h0_0_c611
  · exact C9dR_h0_0_c612
  · exact C9dR_h0_0_c613
  · exact C9dR_h0_0_c614
  · exact C9dR_h0_0_c615
  · exact C9dR_h0_0_c616
  · exact C9dR_h0_0_c617
  · exact C9dR_h0_0_c618
  · exact C9dR_h0_0_c619
  · exact C9dR_h0_0_c620
  · exact C9dR_h0_0_c621
  · exact C9dR_h0_0_c622
  · exact C9dR_h0_0_c623
  · exact C9dR_h0_0_c624
  · exact C9dR_h0_0_c625
  · exact C9dR_h0_0_c626
  · exact C9dR_h0_0_c627
  · exact C9dR_h0_0_c628
  · exact C9dR_h0_0_c629
  · exact C9dR_h0_0_c630
  · exact C9dR_h0_0_c631
  · exact C9dR_h0_0_c632
  · exact C9dR_h0_0_c633
  · exact C9dR_h0_0_c634
  · exact C9dR_h0_0_c635
  · exact C9dR_h0_0_c636
  · exact C9dR_h0_0_c637
  · exact C9dR_h0_0_c638
  · exact C9dR_h0_0_c639

end CFSG.LeanEval.Ore.Fi24S
