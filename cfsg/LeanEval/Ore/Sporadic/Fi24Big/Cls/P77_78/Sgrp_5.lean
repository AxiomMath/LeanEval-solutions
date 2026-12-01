module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P77_78.S_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P77_78_scan_g5 : ∀ j, 200 ≤ j → j < 240 → (((P77_78_cfg.Ts 0 P77_78_cfg.E.idC).drop (j * 600)).take 600).all (okP P77_78_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P77_78_scan_c200
  · exact P77_78_scan_c201
  · exact P77_78_scan_c202
  · exact P77_78_scan_c203
  · exact P77_78_scan_c204
  · exact P77_78_scan_c205
  · exact P77_78_scan_c206
  · exact P77_78_scan_c207
  · exact P77_78_scan_c208
  · exact P77_78_scan_c209
  · exact P77_78_scan_c210
  · exact P77_78_scan_c211
  · exact P77_78_scan_c212
  · exact P77_78_scan_c213
  · exact P77_78_scan_c214
  · exact P77_78_scan_c215
  · exact P77_78_scan_c216
  · exact P77_78_scan_c217
  · exact P77_78_scan_c218
  · exact P77_78_scan_c219
  · exact P77_78_scan_c220
  · exact P77_78_scan_c221
  · exact P77_78_scan_c222
  · exact P77_78_scan_c223
  · exact P77_78_scan_c224
  · exact P77_78_scan_c225
  · exact P77_78_scan_c226
  · exact P77_78_scan_c227
  · exact P77_78_scan_c228
  · exact P77_78_scan_c229
  · exact P77_78_scan_c230
  · exact P77_78_scan_c231
  · exact P77_78_scan_c232
  · exact P77_78_scan_c233
  · exact P77_78_scan_c234
  · exact P77_78_scan_c235
  · exact P77_78_scan_c236
  · exact P77_78_scan_c237
  · exact P77_78_scan_c238
  · exact P77_78_scan_c239

end CFSG.LeanEval.Ore.Fi24S
