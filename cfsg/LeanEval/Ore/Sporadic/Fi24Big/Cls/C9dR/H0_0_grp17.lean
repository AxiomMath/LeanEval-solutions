module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_680
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_681
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_682
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_683
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_684
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_685
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_686
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_687
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_688
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_689
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_690
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_691
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_692
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_693
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_694
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_695
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_696
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_697
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_698
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_699
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_700
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_701
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_702
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_703
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_704
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_705
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_706
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_707
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_708
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_709
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_710
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_711
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_712
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_713
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_714
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_715
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_716
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_717
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_718
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_719

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g17 : ∀ p ∈ [(76646, 274), (76920, 276), (77196, 276), (77472, 278), (77750, 272), (78022, 272), (78294, 274), (78568, 272), (78840, 271), (79111, 275), (79386, 268), (79654, 280), (79934, 274), (80208, 269), (80477, 267), (80744, 274), (81018, 274), (81292, 270), (81562, 274), (81836, 274), (82110, 277), (82387, 272), (82659, 272), (82931, 271), (83202, 268), (83470, 274), (83744, 276), (84020, 272), (84292, 272), (84564, 273), (84837, 273), (85110, 275), (85385, 272), (85657, 277), (85934, 270), (86204, 272), (86476, 271), (86747, 271), (87018, 273), (87291, 275)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c680
  · exact C9dR_h0_0_c681
  · exact C9dR_h0_0_c682
  · exact C9dR_h0_0_c683
  · exact C9dR_h0_0_c684
  · exact C9dR_h0_0_c685
  · exact C9dR_h0_0_c686
  · exact C9dR_h0_0_c687
  · exact C9dR_h0_0_c688
  · exact C9dR_h0_0_c689
  · exact C9dR_h0_0_c690
  · exact C9dR_h0_0_c691
  · exact C9dR_h0_0_c692
  · exact C9dR_h0_0_c693
  · exact C9dR_h0_0_c694
  · exact C9dR_h0_0_c695
  · exact C9dR_h0_0_c696
  · exact C9dR_h0_0_c697
  · exact C9dR_h0_0_c698
  · exact C9dR_h0_0_c699
  · exact C9dR_h0_0_c700
  · exact C9dR_h0_0_c701
  · exact C9dR_h0_0_c702
  · exact C9dR_h0_0_c703
  · exact C9dR_h0_0_c704
  · exact C9dR_h0_0_c705
  · exact C9dR_h0_0_c706
  · exact C9dR_h0_0_c707
  · exact C9dR_h0_0_c708
  · exact C9dR_h0_0_c709
  · exact C9dR_h0_0_c710
  · exact C9dR_h0_0_c711
  · exact C9dR_h0_0_c712
  · exact C9dR_h0_0_c713
  · exact C9dR_h0_0_c714
  · exact C9dR_h0_0_c715
  · exact C9dR_h0_0_c716
  · exact C9dR_h0_0_c717
  · exact C9dR_h0_0_c718
  · exact C9dR_h0_0_c719

end CFSG.LeanEval.Ore.Fi24S
