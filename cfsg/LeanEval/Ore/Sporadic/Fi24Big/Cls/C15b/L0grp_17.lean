module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_680
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_681
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_682
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_683
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_684
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_685
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_686
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_687
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_688
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_689
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_690
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_691
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_692
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_693
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_694
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_695
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_696
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_697
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_698
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_699
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_700
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_701
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_702
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_703
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_704
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_705
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_706
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_707
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_708
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_709
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_710
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_711
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_712
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_713
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_714
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_715
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_716
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_717
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_718
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C15b.L0_719

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C15b_lv0_g17 : ∀ j, 680 ≤ j → j < 720 → (((C15b_cfg.Ts 0 C15b_cfg.E.idC).drop (j * 411)).take 411).all (okT C15b_cfg (C15b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C15b_lv0_c680
  · exact C15b_lv0_c681
  · exact C15b_lv0_c682
  · exact C15b_lv0_c683
  · exact C15b_lv0_c684
  · exact C15b_lv0_c685
  · exact C15b_lv0_c686
  · exact C15b_lv0_c687
  · exact C15b_lv0_c688
  · exact C15b_lv0_c689
  · exact C15b_lv0_c690
  · exact C15b_lv0_c691
  · exact C15b_lv0_c692
  · exact C15b_lv0_c693
  · exact C15b_lv0_c694
  · exact C15b_lv0_c695
  · exact C15b_lv0_c696
  · exact C15b_lv0_c697
  · exact C15b_lv0_c698
  · exact C15b_lv0_c699
  · exact C15b_lv0_c700
  · exact C15b_lv0_c701
  · exact C15b_lv0_c702
  · exact C15b_lv0_c703
  · exact C15b_lv0_c704
  · exact C15b_lv0_c705
  · exact C15b_lv0_c706
  · exact C15b_lv0_c707
  · exact C15b_lv0_c708
  · exact C15b_lv0_c709
  · exact C15b_lv0_c710
  · exact C15b_lv0_c711
  · exact C15b_lv0_c712
  · exact C15b_lv0_c713
  · exact C15b_lv0_c714
  · exact C15b_lv0_c715
  · exact C15b_lv0_c716
  · exact C15b_lv0_c717
  · exact C15b_lv0_c718
  · exact C15b_lv0_c719

end CFSG.LeanEval.Ore.Fi24S
