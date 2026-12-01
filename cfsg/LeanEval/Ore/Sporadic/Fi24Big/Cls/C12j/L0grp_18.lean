module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_720
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_721
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_722
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_723
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_724
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_725
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_726
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_727
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_728
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_729
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_730
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_731
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_732
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_733
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_734
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_735
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_736
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_737
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_738
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_739
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_740
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_741
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_742
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_743
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_744
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_745
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_746
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_747
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_748
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_749
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_750
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_751
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_752
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_753
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_754
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_755
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_756
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_757
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_758
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.L0_759

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C12j_lv0_g18 : ∀ j, 720 ≤ j → j < 760 → (((C12j_cfg.Ts 0 C12j_cfg.E.idC).drop (j * 224)).take 224).all (okT C12j_cfg (C12j_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C12j_lv0_c720
  · exact C12j_lv0_c721
  · exact C12j_lv0_c722
  · exact C12j_lv0_c723
  · exact C12j_lv0_c724
  · exact C12j_lv0_c725
  · exact C12j_lv0_c726
  · exact C12j_lv0_c727
  · exact C12j_lv0_c728
  · exact C12j_lv0_c729
  · exact C12j_lv0_c730
  · exact C12j_lv0_c731
  · exact C12j_lv0_c732
  · exact C12j_lv0_c733
  · exact C12j_lv0_c734
  · exact C12j_lv0_c735
  · exact C12j_lv0_c736
  · exact C12j_lv0_c737
  · exact C12j_lv0_c738
  · exact C12j_lv0_c739
  · exact C12j_lv0_c740
  · exact C12j_lv0_c741
  · exact C12j_lv0_c742
  · exact C12j_lv0_c743
  · exact C12j_lv0_c744
  · exact C12j_lv0_c745
  · exact C12j_lv0_c746
  · exact C12j_lv0_c747
  · exact C12j_lv0_c748
  · exact C12j_lv0_c749
  · exact C12j_lv0_c750
  · exact C12j_lv0_c751
  · exact C12j_lv0_c752
  · exact C12j_lv0_c753
  · exact C12j_lv0_c754
  · exact C12j_lv0_c755
  · exact C12j_lv0_c756
  · exact C12j_lv0_c757
  · exact C12j_lv0_c758
  · exact C12j_lv0_c759

end CFSG.LeanEval.Ore.Fi24S
