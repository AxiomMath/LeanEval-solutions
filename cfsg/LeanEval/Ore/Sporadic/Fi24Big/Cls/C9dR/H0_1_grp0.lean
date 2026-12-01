module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_37
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_38
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_39

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g0 : ∀ p ∈ [(0, 279), (279, 274), (553, 274), (827, 274), (1101, 277), (1378, 274), (1652, 275), (1927, 273), (2200, 272), (2472, 277), (2749, 276), (3025, 276), (3301, 272), (3573, 273), (3846, 270), (4116, 277), (4393, 276), (4669, 281), (4950, 274), (5224, 270), (5494, 273), (5767, 272), (6039, 274), (6313, 275), (6588, 275), (6863, 268), (7131, 275), (7406, 271), (7677, 275), (7952, 274), (8226, 273), (8499, 276), (8775, 275), (9050, 275), (9325, 275), (9600, 281), (9881, 278), (10159, 275), (10434, 277), (10711, 275)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c0
  · exact C9dR_h0_1_c1
  · exact C9dR_h0_1_c2
  · exact C9dR_h0_1_c3
  · exact C9dR_h0_1_c4
  · exact C9dR_h0_1_c5
  · exact C9dR_h0_1_c6
  · exact C9dR_h0_1_c7
  · exact C9dR_h0_1_c8
  · exact C9dR_h0_1_c9
  · exact C9dR_h0_1_c10
  · exact C9dR_h0_1_c11
  · exact C9dR_h0_1_c12
  · exact C9dR_h0_1_c13
  · exact C9dR_h0_1_c14
  · exact C9dR_h0_1_c15
  · exact C9dR_h0_1_c16
  · exact C9dR_h0_1_c17
  · exact C9dR_h0_1_c18
  · exact C9dR_h0_1_c19
  · exact C9dR_h0_1_c20
  · exact C9dR_h0_1_c21
  · exact C9dR_h0_1_c22
  · exact C9dR_h0_1_c23
  · exact C9dR_h0_1_c24
  · exact C9dR_h0_1_c25
  · exact C9dR_h0_1_c26
  · exact C9dR_h0_1_c27
  · exact C9dR_h0_1_c28
  · exact C9dR_h0_1_c29
  · exact C9dR_h0_1_c30
  · exact C9dR_h0_1_c31
  · exact C9dR_h0_1_c32
  · exact C9dR_h0_1_c33
  · exact C9dR_h0_1_c34
  · exact C9dR_h0_1_c35
  · exact C9dR_h0_1_c36
  · exact C9dR_h0_1_c37
  · exact C9dR_h0_1_c38
  · exact C9dR_h0_1_c39

end CFSG.LeanEval.Ore.Fi24S
