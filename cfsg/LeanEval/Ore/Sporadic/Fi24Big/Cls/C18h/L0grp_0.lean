module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.L0_39

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C18h_lv0_g0 : ∀ j, 0 ≤ j → j < 40 → (((C18h_cfg.Ts 0 C18h_cfg.E.idC).drop (j * 1047)).take 1047).all (okT C18h_cfg (C18h_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C18h_lv0_c0
  · exact C18h_lv0_c1
  · exact C18h_lv0_c2
  · exact C18h_lv0_c3
  · exact C18h_lv0_c4
  · exact C18h_lv0_c5
  · exact C18h_lv0_c6
  · exact C18h_lv0_c7
  · exact C18h_lv0_c8
  · exact C18h_lv0_c9
  · exact C18h_lv0_c10
  · exact C18h_lv0_c11
  · exact C18h_lv0_c12
  · exact C18h_lv0_c13
  · exact C18h_lv0_c14
  · exact C18h_lv0_c15
  · exact C18h_lv0_c16
  · exact C18h_lv0_c17
  · exact C18h_lv0_c18
  · exact C18h_lv0_c19
  · exact C18h_lv0_c20
  · exact C18h_lv0_c21
  · exact C18h_lv0_c22
  · exact C18h_lv0_c23
  · exact C18h_lv0_c24
  · exact C18h_lv0_c25
  · exact C18h_lv0_c26
  · exact C18h_lv0_c27
  · exact C18h_lv0_c28
  · exact C18h_lv0_c29
  · exact C18h_lv0_c30
  · exact C18h_lv0_c31
  · exact C18h_lv0_c32
  · exact C18h_lv0_c33
  · exact C18h_lv0_c34
  · exact C18h_lv0_c35
  · exact C18h_lv0_c36
  · exact C18h_lv0_c37
  · exact C18h_lv0_c38
  · exact C18h_lv0_c39

end CFSG.LeanEval.Ore.Fi24S
