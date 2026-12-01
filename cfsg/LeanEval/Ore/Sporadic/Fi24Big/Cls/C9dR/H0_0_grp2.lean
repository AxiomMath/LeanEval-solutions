module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_80
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_81
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_82
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_83
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_84
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_85
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_86
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_87
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_88
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_89
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_90
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_91
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_92
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_93
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_94
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_95
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_96
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_97
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_98
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_99
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_100
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_101
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_102
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_103
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_104
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_105
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_106
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_107
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_108
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_109
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_110
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_111
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_112
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_113
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_114
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_115
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_116
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_117
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_118
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_119

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g2 : ∀ p ∈ [(11970, 29), (11999, 1), (12000, 86), (12086, 1), (12087, 31), (12118, 1), (12119, 33), (12152, 1), (12153, 83), (12236, 1), (12237, 274), (12511, 101), (12612, 1), (12613, 134), (12747, 1), (12748, 50), (12798, 1), (12799, 39), (12838, 1), (12839, 98), (12937, 1), (12938, 13), (12951, 1), (12952, 1), (12953, 57), (13010, 1), (13011, 60), (13071, 1), (13072, 86), (13158, 1), (13159, 49), (13208, 1), (13209, 134), (13343, 1), (13344, 9), (13353, 1), (13354, 166), (13520, 1), (13521, 127), (13648, 1)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c80
  · exact C9dR_h0_0_c81
  · exact C9dR_h0_0_c82
  · exact C9dR_h0_0_c83
  · exact C9dR_h0_0_c84
  · exact C9dR_h0_0_c85
  · exact C9dR_h0_0_c86
  · exact C9dR_h0_0_c87
  · exact C9dR_h0_0_c88
  · exact C9dR_h0_0_c89
  · exact C9dR_h0_0_c90
  · exact C9dR_h0_0_c91
  · exact C9dR_h0_0_c92
  · exact C9dR_h0_0_c93
  · exact C9dR_h0_0_c94
  · exact C9dR_h0_0_c95
  · exact C9dR_h0_0_c96
  · exact C9dR_h0_0_c97
  · exact C9dR_h0_0_c98
  · exact C9dR_h0_0_c99
  · exact C9dR_h0_0_c100
  · exact C9dR_h0_0_c101
  · exact C9dR_h0_0_c102
  · exact C9dR_h0_0_c103
  · exact C9dR_h0_0_c104
  · exact C9dR_h0_0_c105
  · exact C9dR_h0_0_c106
  · exact C9dR_h0_0_c107
  · exact C9dR_h0_0_c108
  · exact C9dR_h0_0_c109
  · exact C9dR_h0_0_c110
  · exact C9dR_h0_0_c111
  · exact C9dR_h0_0_c112
  · exact C9dR_h0_0_c113
  · exact C9dR_h0_0_c114
  · exact C9dR_h0_0_c115
  · exact C9dR_h0_0_c116
  · exact C9dR_h0_0_c117
  · exact C9dR_h0_0_c118
  · exact C9dR_h0_0_c119

end CFSG.LeanEval.Ore.Fi24S
