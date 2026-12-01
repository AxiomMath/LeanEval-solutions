module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g2 : ∀ p ∈ [(21933, 279), (22212, 277), (22489, 273), (22762, 274), (23036, 279), (23315, 276), (23591, 274), (23865, 276), (24141, 272), (24413, 275), (24688, 270), (24958, 271), (25229, 275), (25504, 276), (25780, 274), (26054, 275), (26329, 273), (26602, 275), (26877, 274), (27151, 273), (27424, 274), (27698, 282), (27980, 277), (28257, 278), (28535, 282), (28817, 280), (29097, 279), (29376, 275), (29651, 273), (29924, 271), (30195, 274), (30469, 271), (30740, 272), (31012, 279), (31291, 273), (31564, 272), (31836, 276), (32112, 271), (32383, 274), (32657, 272)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c80
  · exact C9dR_h0_1_c81
  · exact C9dR_h0_1_c82
  · exact C9dR_h0_1_c83
  · exact C9dR_h0_1_c84
  · exact C9dR_h0_1_c85
  · exact C9dR_h0_1_c86
  · exact C9dR_h0_1_c87
  · exact C9dR_h0_1_c88
  · exact C9dR_h0_1_c89
  · exact C9dR_h0_1_c90
  · exact C9dR_h0_1_c91
  · exact C9dR_h0_1_c92
  · exact C9dR_h0_1_c93
  · exact C9dR_h0_1_c94
  · exact C9dR_h0_1_c95
  · exact C9dR_h0_1_c96
  · exact C9dR_h0_1_c97
  · exact C9dR_h0_1_c98
  · exact C9dR_h0_1_c99
  · exact C9dR_h0_1_c100
  · exact C9dR_h0_1_c101
  · exact C9dR_h0_1_c102
  · exact C9dR_h0_1_c103
  · exact C9dR_h0_1_c104
  · exact C9dR_h0_1_c105
  · exact C9dR_h0_1_c106
  · exact C9dR_h0_1_c107
  · exact C9dR_h0_1_c108
  · exact C9dR_h0_1_c109
  · exact C9dR_h0_1_c110
  · exact C9dR_h0_1_c111
  · exact C9dR_h0_1_c112
  · exact C9dR_h0_1_c113
  · exact C9dR_h0_1_c114
  · exact C9dR_h0_1_c115
  · exact C9dR_h0_1_c116
  · exact C9dR_h0_1_c117
  · exact C9dR_h0_1_c118
  · exact C9dR_h0_1_c119

end CFSG.LeanEval.Ore.Fi24S
