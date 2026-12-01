module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.S_39

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P103_104_scan_g0 : ∀ j, 0 ≤ j → j < 40 → (((P103_104_cfg.Ts 0 P103_104_cfg.E.idC).drop (j * 600)).take 600).all (okP P103_104_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P103_104_scan_c0
  · exact P103_104_scan_c1
  · exact P103_104_scan_c2
  · exact P103_104_scan_c3
  · exact P103_104_scan_c4
  · exact P103_104_scan_c5
  · exact P103_104_scan_c6
  · exact P103_104_scan_c7
  · exact P103_104_scan_c8
  · exact P103_104_scan_c9
  · exact P103_104_scan_c10
  · exact P103_104_scan_c11
  · exact P103_104_scan_c12
  · exact P103_104_scan_c13
  · exact P103_104_scan_c14
  · exact P103_104_scan_c15
  · exact P103_104_scan_c16
  · exact P103_104_scan_c17
  · exact P103_104_scan_c18
  · exact P103_104_scan_c19
  · exact P103_104_scan_c20
  · exact P103_104_scan_c21
  · exact P103_104_scan_c22
  · exact P103_104_scan_c23
  · exact P103_104_scan_c24
  · exact P103_104_scan_c25
  · exact P103_104_scan_c26
  · exact P103_104_scan_c27
  · exact P103_104_scan_c28
  · exact P103_104_scan_c29
  · exact P103_104_scan_c30
  · exact P103_104_scan_c31
  · exact P103_104_scan_c32
  · exact P103_104_scan_c33
  · exact P103_104_scan_c34
  · exact P103_104_scan_c35
  · exact P103_104_scan_c36
  · exact P103_104_scan_c37
  · exact P103_104_scan_c38
  · exact P103_104_scan_c39

end CFSG.LeanEval.Ore.Fi24S
