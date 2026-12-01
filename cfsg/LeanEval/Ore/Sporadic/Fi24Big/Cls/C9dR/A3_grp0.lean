module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_39

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g0 : ∀ p ∈ [(0, 293), (293, 269), (562, 269), (831, 273), (1104, 272), (1376, 273), (1649, 285), (1934, 288), (2222, 271), (2493, 269), (2762, 272), (3034, 268), (3302, 267), (3569, 271), (3840, 266), (4106, 270), (4376, 277), (4653, 272), (4925, 275), (5200, 268), (5468, 273), (5741, 275), (6016, 271), (6287, 271), (6558, 273), (6831, 272), (7103, 282), (7385, 274), (7659, 270), (7929, 272), (8201, 270), (8471, 271), (8742, 268), (9010, 274), (9284, 272), (9556, 269), (9825, 274), (10099, 272), (10371, 270), (10641, 268)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c0
  · exact C9dR_a3_c1
  · exact C9dR_a3_c2
  · exact C9dR_a3_c3
  · exact C9dR_a3_c4
  · exact C9dR_a3_c5
  · exact C9dR_a3_c6
  · exact C9dR_a3_c7
  · exact C9dR_a3_c8
  · exact C9dR_a3_c9
  · exact C9dR_a3_c10
  · exact C9dR_a3_c11
  · exact C9dR_a3_c12
  · exact C9dR_a3_c13
  · exact C9dR_a3_c14
  · exact C9dR_a3_c15
  · exact C9dR_a3_c16
  · exact C9dR_a3_c17
  · exact C9dR_a3_c18
  · exact C9dR_a3_c19
  · exact C9dR_a3_c20
  · exact C9dR_a3_c21
  · exact C9dR_a3_c22
  · exact C9dR_a3_c23
  · exact C9dR_a3_c24
  · exact C9dR_a3_c25
  · exact C9dR_a3_c26
  · exact C9dR_a3_c27
  · exact C9dR_a3_c28
  · exact C9dR_a3_c29
  · exact C9dR_a3_c30
  · exact C9dR_a3_c31
  · exact C9dR_a3_c32
  · exact C9dR_a3_c33
  · exact C9dR_a3_c34
  · exact C9dR_a3_c35
  · exact C9dR_a3_c36
  · exact C9dR_a3_c37
  · exact C9dR_a3_c38
  · exact C9dR_a3_c39

end CFSG.LeanEval.Ore.Fi24S
