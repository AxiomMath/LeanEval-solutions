module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_760
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_761
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_762
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_763
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_764
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_765
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_766
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_767
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_768
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_769
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_770
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_771
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_772
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_773
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_774
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_775
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_776
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_777
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_778
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_779
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_780
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_781
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_782
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_783
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_784
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_785
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_786
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_787
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_788
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_789
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_790
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_791
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_792
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_793
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_794
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_795
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_796
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_797
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_798
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L0_799

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lv0_g19 : ∀ j, 760 ≤ j → j < 800 → (((C6k_cfg.Ts 0 C6k_cfg.E.idC).drop (j * 226)).take 226).all (okT C6k_cfg (C6k_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C6k_lv0_c760
  · exact C6k_lv0_c761
  · exact C6k_lv0_c762
  · exact C6k_lv0_c763
  · exact C6k_lv0_c764
  · exact C6k_lv0_c765
  · exact C6k_lv0_c766
  · exact C6k_lv0_c767
  · exact C6k_lv0_c768
  · exact C6k_lv0_c769
  · exact C6k_lv0_c770
  · exact C6k_lv0_c771
  · exact C6k_lv0_c772
  · exact C6k_lv0_c773
  · exact C6k_lv0_c774
  · exact C6k_lv0_c775
  · exact C6k_lv0_c776
  · exact C6k_lv0_c777
  · exact C6k_lv0_c778
  · exact C6k_lv0_c779
  · exact C6k_lv0_c780
  · exact C6k_lv0_c781
  · exact C6k_lv0_c782
  · exact C6k_lv0_c783
  · exact C6k_lv0_c784
  · exact C6k_lv0_c785
  · exact C6k_lv0_c786
  · exact C6k_lv0_c787
  · exact C6k_lv0_c788
  · exact C6k_lv0_c789
  · exact C6k_lv0_c790
  · exact C6k_lv0_c791
  · exact C6k_lv0_c792
  · exact C6k_lv0_c793
  · exact C6k_lv0_c794
  · exact C6k_lv0_c795
  · exact C6k_lv0_c796
  · exact C6k_lv0_c797
  · exact C6k_lv0_c798
  · exact C6k_lv0_c799

end CFSG.LeanEval.Ore.Fi24S
