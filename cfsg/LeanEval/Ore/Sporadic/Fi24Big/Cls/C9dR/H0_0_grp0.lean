module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_39

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g0 : ∀ p ∈ [(0, 277), (277, 278), (555, 277), (832, 277), (1109, 277), (1386, 118), (1504, 1), (1505, 23), (1528, 1), (1529, 147), (1676, 1), (1677, 91), (1768, 1), (1769, 189), (1958, 1), (1959, 279), (2238, 276), (2514, 277), (2791, 275), (3066, 280), (3346, 278), (3624, 275), (3899, 275), (4174, 276), (4450, 270), (4720, 271), (4991, 268), (5259, 210), (5469, 1), (5470, 273), (5743, 274), (6017, 277), (6294, 275), (6569, 274), (6843, 185), (7028, 1), (7029, 55), (7084, 1), (7085, 13), (7098, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c0
  · exact C9dR_h0_0_c1
  · exact C9dR_h0_0_c2
  · exact C9dR_h0_0_c3
  · exact C9dR_h0_0_c4
  · exact C9dR_h0_0_c5
  · exact C9dR_h0_0_c6
  · exact C9dR_h0_0_c7
  · exact C9dR_h0_0_c8
  · exact C9dR_h0_0_c9
  · exact C9dR_h0_0_c10
  · exact C9dR_h0_0_c11
  · exact C9dR_h0_0_c12
  · exact C9dR_h0_0_c13
  · exact C9dR_h0_0_c14
  · exact C9dR_h0_0_c15
  · exact C9dR_h0_0_c16
  · exact C9dR_h0_0_c17
  · exact C9dR_h0_0_c18
  · exact C9dR_h0_0_c19
  · exact C9dR_h0_0_c20
  · exact C9dR_h0_0_c21
  · exact C9dR_h0_0_c22
  · exact C9dR_h0_0_c23
  · exact C9dR_h0_0_c24
  · exact C9dR_h0_0_c25
  · exact C9dR_h0_0_c26
  · exact C9dR_h0_0_c27
  · exact C9dR_h0_0_c28
  · exact C9dR_h0_0_c29
  · exact C9dR_h0_0_c30
  · exact C9dR_h0_0_c31
  · exact C9dR_h0_0_c32
  · exact C9dR_h0_0_c33
  · exact C9dR_h0_0_c34
  · exact C9dR_h0_0_c35
  · exact C9dR_h0_0_c36
  · exact C9dR_h0_0_c37
  · exact C9dR_h0_0_c38
  · exact C9dR_h0_0_c39

end CFSG.LeanEval.Ore.Fi24S
