module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L3_39

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lv3_g0 : ∀ j, 0 ≤ j → j < 40 → (((C18h_cfg.Ts 3 C18h_cfg.E.idC).drop (j * 964)).take 964).all (okT C18h_cfg (C18h_A 3) 3) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18h_lv3_c0
  · exact C18h_lv3_c1
  · exact C18h_lv3_c2
  · exact C18h_lv3_c3
  · exact C18h_lv3_c4
  · exact C18h_lv3_c5
  · exact C18h_lv3_c6
  · exact C18h_lv3_c7
  · exact C18h_lv3_c8
  · exact C18h_lv3_c9
  · exact C18h_lv3_c10
  · exact C18h_lv3_c11
  · exact C18h_lv3_c12
  · exact C18h_lv3_c13
  · exact C18h_lv3_c14
  · exact C18h_lv3_c15
  · exact C18h_lv3_c16
  · exact C18h_lv3_c17
  · exact C18h_lv3_c18
  · exact C18h_lv3_c19
  · exact C18h_lv3_c20
  · exact C18h_lv3_c21
  · exact C18h_lv3_c22
  · exact C18h_lv3_c23
  · exact C18h_lv3_c24
  · exact C18h_lv3_c25
  · exact C18h_lv3_c26
  · exact C18h_lv3_c27
  · exact C18h_lv3_c28
  · exact C18h_lv3_c29
  · exact C18h_lv3_c30
  · exact C18h_lv3_c31
  · exact C18h_lv3_c32
  · exact C18h_lv3_c33
  · exact C18h_lv3_c34
  · exact C18h_lv3_c35
  · exact C18h_lv3_c36
  · exact C18h_lv3_c37
  · exact C18h_lv3_c38
  · exact C18h_lv3_c39

end CFSG.LeanEval.Ore.Fi24S
