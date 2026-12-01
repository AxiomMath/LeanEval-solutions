module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_760
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_761
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_762
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_763
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_764
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_765
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_766
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_767
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_768
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_769
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_770
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_771
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_772
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_773
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_774
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_775
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_776
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_777
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_778
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_779
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_780
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_781
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_782
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_783
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_784
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_785
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_786
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_787
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_788
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_789
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_790
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_791
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_792
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_793
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_794
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_795
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_796
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_797
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_798
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.L0_799

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C29b_lv0_g19 : ∀ j, 760 ≤ j → j < 800 → (((C29b_cfg.Ts 0 C29b_cfg.E.idC).drop (j * 235)).take 235).all (okT C29b_cfg (C29b_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C29b_lv0_c760
  · exact C29b_lv0_c761
  · exact C29b_lv0_c762
  · exact C29b_lv0_c763
  · exact C29b_lv0_c764
  · exact C29b_lv0_c765
  · exact C29b_lv0_c766
  · exact C29b_lv0_c767
  · exact C29b_lv0_c768
  · exact C29b_lv0_c769
  · exact C29b_lv0_c770
  · exact C29b_lv0_c771
  · exact C29b_lv0_c772
  · exact C29b_lv0_c773
  · exact C29b_lv0_c774
  · exact C29b_lv0_c775
  · exact C29b_lv0_c776
  · exact C29b_lv0_c777
  · exact C29b_lv0_c778
  · exact C29b_lv0_c779
  · exact C29b_lv0_c780
  · exact C29b_lv0_c781
  · exact C29b_lv0_c782
  · exact C29b_lv0_c783
  · exact C29b_lv0_c784
  · exact C29b_lv0_c785
  · exact C29b_lv0_c786
  · exact C29b_lv0_c787
  · exact C29b_lv0_c788
  · exact C29b_lv0_c789
  · exact C29b_lv0_c790
  · exact C29b_lv0_c791
  · exact C29b_lv0_c792
  · exact C29b_lv0_c793
  · exact C29b_lv0_c794
  · exact C29b_lv0_c795
  · exact C29b_lv0_c796
  · exact C29b_lv0_c797
  · exact C29b_lv0_c798
  · exact C29b_lv0_c799

end CFSG.LeanEval.Ore.Fi24S
