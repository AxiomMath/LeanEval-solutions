module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_160
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_161
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_162
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_163
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_164
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_165
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_166
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_167
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_168
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_169
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_170
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_171
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_172
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_173
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_174
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_175
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_176
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_177
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_178
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_179
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_180
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_181
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_182
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_183
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_184
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_185
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_186
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_187
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_188
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_189
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_190
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_191
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_192
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_193
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_194
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_195
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_196
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_197
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_198
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P45_46.S_199

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P45_46_scan_g4 : ∀ j, 160 ≤ j → j < 200 → (((P45_46_cfg.Ts 0 P45_46_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P45_46_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P45_46_scan_c160
  · exact P45_46_scan_c161
  · exact P45_46_scan_c162
  · exact P45_46_scan_c163
  · exact P45_46_scan_c164
  · exact P45_46_scan_c165
  · exact P45_46_scan_c166
  · exact P45_46_scan_c167
  · exact P45_46_scan_c168
  · exact P45_46_scan_c169
  · exact P45_46_scan_c170
  · exact P45_46_scan_c171
  · exact P45_46_scan_c172
  · exact P45_46_scan_c173
  · exact P45_46_scan_c174
  · exact P45_46_scan_c175
  · exact P45_46_scan_c176
  · exact P45_46_scan_c177
  · exact P45_46_scan_c178
  · exact P45_46_scan_c179
  · exact P45_46_scan_c180
  · exact P45_46_scan_c181
  · exact P45_46_scan_c182
  · exact P45_46_scan_c183
  · exact P45_46_scan_c184
  · exact P45_46_scan_c185
  · exact P45_46_scan_c186
  · exact P45_46_scan_c187
  · exact P45_46_scan_c188
  · exact P45_46_scan_c189
  · exact P45_46_scan_c190
  · exact P45_46_scan_c191
  · exact P45_46_scan_c192
  · exact P45_46_scan_c193
  · exact P45_46_scan_c194
  · exact P45_46_scan_c195
  · exact P45_46_scan_c196
  · exact P45_46_scan_c197
  · exact P45_46_scan_c198
  · exact P45_46_scan_c199

end CFSG.LeanEval.Ore.Fi24S
