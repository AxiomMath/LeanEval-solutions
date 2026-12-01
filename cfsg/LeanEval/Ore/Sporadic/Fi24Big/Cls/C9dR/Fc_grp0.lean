module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_10
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_11
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_12
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_13
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_14
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_15
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_16
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_17
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_18
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_19
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_20
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_21
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_22
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_23
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_24
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_25
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_26
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_27
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_28
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_29
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_30
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_31
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_32
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_33
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_34
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_35
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_36
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_37

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_fc_g0 : ∀ p ∈ [(0, 40), (40, 40), (80, 40), (120, 40), (160, 40), (200, 40), (240, 40), (280, 40), (320, 40), (360, 40), (400, 40), (440, 40), (480, 40), (520, 40), (560, 40), (600, 40), (640, 40), (680, 40), (720, 40), (760, 40), (800, 40), (840, 40), (880, 40), (920, 40), (960, 40), (1000, 40), (1040, 40), (1080, 40), (1120, 40), (1160, 40), (1200, 40), (1240, 40), (1280, 40), (1320, 40), (1360, 40), (1400, 40), (1440, 40), (1480, 5)], (((C9dR_F).drop p.1).take p.2).all (fixChk C9dR_cs 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_fc_c0
  · exact C9dR_fc_c1
  · exact C9dR_fc_c2
  · exact C9dR_fc_c3
  · exact C9dR_fc_c4
  · exact C9dR_fc_c5
  · exact C9dR_fc_c6
  · exact C9dR_fc_c7
  · exact C9dR_fc_c8
  · exact C9dR_fc_c9
  · exact C9dR_fc_c10
  · exact C9dR_fc_c11
  · exact C9dR_fc_c12
  · exact C9dR_fc_c13
  · exact C9dR_fc_c14
  · exact C9dR_fc_c15
  · exact C9dR_fc_c16
  · exact C9dR_fc_c17
  · exact C9dR_fc_c18
  · exact C9dR_fc_c19
  · exact C9dR_fc_c20
  · exact C9dR_fc_c21
  · exact C9dR_fc_c22
  · exact C9dR_fc_c23
  · exact C9dR_fc_c24
  · exact C9dR_fc_c25
  · exact C9dR_fc_c26
  · exact C9dR_fc_c27
  · exact C9dR_fc_c28
  · exact C9dR_fc_c29
  · exact C9dR_fc_c30
  · exact C9dR_fc_c31
  · exact C9dR_fc_c32
  · exact C9dR_fc_c33
  · exact C9dR_fc_c34
  · exact C9dR_fc_c35
  · exact C9dR_fc_c36
  · exact C9dR_fc_c37

end CFSG.LeanEval.Ore.Fi24S
