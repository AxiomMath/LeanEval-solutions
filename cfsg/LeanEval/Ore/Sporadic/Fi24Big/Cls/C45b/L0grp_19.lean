module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_760
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_761
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_762
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_763
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_764
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_765
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_766
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_767
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_768
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_769
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_770
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_771
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_772
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_773
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_774
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_775
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_776
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_777
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_778
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_779
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_780
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C45b.L0_781

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C45b_lv0_g19 : ∀ j, 760 ≤ j → j < 782 → (((C45b_cfg.Ts 0 C45b_cfg.E.idC).drop (j * 393)).take 393).all (okT C45b_cfg (C45b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C45b_lv0_c760
  · exact C45b_lv0_c761
  · exact C45b_lv0_c762
  · exact C45b_lv0_c763
  · exact C45b_lv0_c764
  · exact C45b_lv0_c765
  · exact C45b_lv0_c766
  · exact C45b_lv0_c767
  · exact C45b_lv0_c768
  · exact C45b_lv0_c769
  · exact C45b_lv0_c770
  · exact C45b_lv0_c771
  · exact C45b_lv0_c772
  · exact C45b_lv0_c773
  · exact C45b_lv0_c774
  · exact C45b_lv0_c775
  · exact C45b_lv0_c776
  · exact C45b_lv0_c777
  · exact C45b_lv0_c778
  · exact C45b_lv0_c779
  · exact C45b_lv0_c780
  · exact C45b_lv0_c781

end CFSG.LeanEval.Ore.Fi24S
