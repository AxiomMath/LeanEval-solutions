module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g4 : ∀ p ∈ [(16944, 176), (17120, 1), (17121, 274), (17395, 169), (17564, 1), (17565, 30), (17595, 1), (17596, 273), (17869, 276), (18145, 110), (18255, 1), (18256, 254), (18510, 1), (18511, 272), (18783, 273), (19056, 271), (19327, 216), (19543, 1), (19544, 31), (19575, 1), (19576, 276), (19852, 268), (20120, 72), (20192, 1), (20193, 129), (20322, 1), (20323, 32), (20355, 1), (20356, 275), (20631, 144), (20775, 1), (20776, 158), (20934, 1), (20935, 275), (21210, 273), (21483, 272), (21755, 272), (22027, 30), (22057, 1), (22058, 280)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c160
  · exact C9dR_h0_0_c161
  · exact C9dR_h0_0_c162
  · exact C9dR_h0_0_c163
  · exact C9dR_h0_0_c164
  · exact C9dR_h0_0_c165
  · exact C9dR_h0_0_c166
  · exact C9dR_h0_0_c167
  · exact C9dR_h0_0_c168
  · exact C9dR_h0_0_c169
  · exact C9dR_h0_0_c170
  · exact C9dR_h0_0_c171
  · exact C9dR_h0_0_c172
  · exact C9dR_h0_0_c173
  · exact C9dR_h0_0_c174
  · exact C9dR_h0_0_c175
  · exact C9dR_h0_0_c176
  · exact C9dR_h0_0_c177
  · exact C9dR_h0_0_c178
  · exact C9dR_h0_0_c179
  · exact C9dR_h0_0_c180
  · exact C9dR_h0_0_c181
  · exact C9dR_h0_0_c182
  · exact C9dR_h0_0_c183
  · exact C9dR_h0_0_c184
  · exact C9dR_h0_0_c185
  · exact C9dR_h0_0_c186
  · exact C9dR_h0_0_c187
  · exact C9dR_h0_0_c188
  · exact C9dR_h0_0_c189
  · exact C9dR_h0_0_c190
  · exact C9dR_h0_0_c191
  · exact C9dR_h0_0_c192
  · exact C9dR_h0_0_c193
  · exact C9dR_h0_0_c194
  · exact C9dR_h0_0_c195
  · exact C9dR_h0_0_c196
  · exact C9dR_h0_0_c197
  · exact C9dR_h0_0_c198
  · exact C9dR_h0_0_c199

end CFSG.LeanEval.Ore.Fi24S
