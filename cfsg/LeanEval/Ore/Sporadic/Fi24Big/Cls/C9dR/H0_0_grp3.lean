module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_120
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_121
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_122
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_123
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_124
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_125
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_126
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_127
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_128
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_129
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_130
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_131
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_132
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_133
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_134
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_135
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_136
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_137
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_138
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_139
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_140
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_141
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_142
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_143
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_144
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_145
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_146
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_147
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_148
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_149
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_150
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_151
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_152
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_153
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_154
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_155
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_156
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_157
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_158
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_159

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g3 : ∀ p ∈ [(13649, 134), (13783, 1), (13784, 42), (13826, 1), (13827, 1), (13828, 9), (13837, 1), (13838, 110), (13948, 1), (13949, 17), (13966, 1), (13967, 68), (14035, 1), (14036, 116), (14152, 1), (14153, 25), (14178, 1), (14179, 1), (14180, 95), (14275, 1), (14276, 277), (14553, 273), (14826, 157), (14983, 1), (14984, 117), (15101, 1), (15102, 20), (15122, 1), (15123, 15), (15138, 1), (15139, 6), (15145, 1), (15146, 276), (15422, 278), (15700, 144), (15844, 1), (15845, 273), (16118, 276), (16394, 273), (16667, 277)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c120
  · exact C9dR_h0_0_c121
  · exact C9dR_h0_0_c122
  · exact C9dR_h0_0_c123
  · exact C9dR_h0_0_c124
  · exact C9dR_h0_0_c125
  · exact C9dR_h0_0_c126
  · exact C9dR_h0_0_c127
  · exact C9dR_h0_0_c128
  · exact C9dR_h0_0_c129
  · exact C9dR_h0_0_c130
  · exact C9dR_h0_0_c131
  · exact C9dR_h0_0_c132
  · exact C9dR_h0_0_c133
  · exact C9dR_h0_0_c134
  · exact C9dR_h0_0_c135
  · exact C9dR_h0_0_c136
  · exact C9dR_h0_0_c137
  · exact C9dR_h0_0_c138
  · exact C9dR_h0_0_c139
  · exact C9dR_h0_0_c140
  · exact C9dR_h0_0_c141
  · exact C9dR_h0_0_c142
  · exact C9dR_h0_0_c143
  · exact C9dR_h0_0_c144
  · exact C9dR_h0_0_c145
  · exact C9dR_h0_0_c146
  · exact C9dR_h0_0_c147
  · exact C9dR_h0_0_c148
  · exact C9dR_h0_0_c149
  · exact C9dR_h0_0_c150
  · exact C9dR_h0_0_c151
  · exact C9dR_h0_0_c152
  · exact C9dR_h0_0_c153
  · exact C9dR_h0_0_c154
  · exact C9dR_h0_0_c155
  · exact C9dR_h0_0_c156
  · exact C9dR_h0_0_c157
  · exact C9dR_h0_0_c158
  · exact C9dR_h0_0_c159

end CFSG.LeanEval.Ore.Fi24S
