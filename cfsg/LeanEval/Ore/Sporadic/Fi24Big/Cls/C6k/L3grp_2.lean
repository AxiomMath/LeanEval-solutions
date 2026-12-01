module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C6k.L3_96

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C6k_lv3_g2 : ∀ j, 80 ≤ j → j < 97 → (((C6k_cfg.Ts 3 C6k_cfg.E.idC).drop (j * 963)).take 963).all (okT C6k_cfg (C6k_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C6k_lv3_c80
  · exact C6k_lv3_c81
  · exact C6k_lv3_c82
  · exact C6k_lv3_c83
  · exact C6k_lv3_c84
  · exact C6k_lv3_c85
  · exact C6k_lv3_c86
  · exact C6k_lv3_c87
  · exact C6k_lv3_c88
  · exact C6k_lv3_c89
  · exact C6k_lv3_c90
  · exact C6k_lv3_c91
  · exact C6k_lv3_c92
  · exact C6k_lv3_c93
  · exact C6k_lv3_c94
  · exact C6k_lv3_c95
  · exact C6k_lv3_c96

end CFSG.LeanEval.Ore.Fi24S
