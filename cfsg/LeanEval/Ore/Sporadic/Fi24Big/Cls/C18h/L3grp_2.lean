module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_96

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lv3_g2 : ∀ j, 80 ≤ j → j < 97 → (((C18h_cfg.Ts 3 C18h_cfg.E.idC).drop (j * 964)).take 964).all (okT C18h_cfg (C18h_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18h_lv3_c80
  · exact C18h_lv3_c81
  · exact C18h_lv3_c82
  · exact C18h_lv3_c83
  · exact C18h_lv3_c84
  · exact C18h_lv3_c85
  · exact C18h_lv3_c86
  · exact C18h_lv3_c87
  · exact C18h_lv3_c88
  · exact C18h_lv3_c89
  · exact C18h_lv3_c90
  · exact C18h_lv3_c91
  · exact C18h_lv3_c92
  · exact C18h_lv3_c93
  · exact C18h_lv3_c94
  · exact C18h_lv3_c95
  · exact C18h_lv3_c96

end CFSG.LeanEval.Ore.Fi24S
