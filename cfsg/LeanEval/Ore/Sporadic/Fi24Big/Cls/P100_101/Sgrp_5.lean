module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.S_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P100_101_scan_g5 : ∀ j, 200 ≤ j → j < 240 → (((P100_101_cfg.Ts 0 P100_101_cfg.E.idC).drop (j * 1000)).take 1000).all (okP P100_101_cfg) = true := by
  intro j h1 h2
  interval_cases j
  · exact P100_101_scan_c200
  · exact P100_101_scan_c201
  · exact P100_101_scan_c202
  · exact P100_101_scan_c203
  · exact P100_101_scan_c204
  · exact P100_101_scan_c205
  · exact P100_101_scan_c206
  · exact P100_101_scan_c207
  · exact P100_101_scan_c208
  · exact P100_101_scan_c209
  · exact P100_101_scan_c210
  · exact P100_101_scan_c211
  · exact P100_101_scan_c212
  · exact P100_101_scan_c213
  · exact P100_101_scan_c214
  · exact P100_101_scan_c215
  · exact P100_101_scan_c216
  · exact P100_101_scan_c217
  · exact P100_101_scan_c218
  · exact P100_101_scan_c219
  · exact P100_101_scan_c220
  · exact P100_101_scan_c221
  · exact P100_101_scan_c222
  · exact P100_101_scan_c223
  · exact P100_101_scan_c224
  · exact P100_101_scan_c225
  · exact P100_101_scan_c226
  · exact P100_101_scan_c227
  · exact P100_101_scan_c228
  · exact P100_101_scan_c229
  · exact P100_101_scan_c230
  · exact P100_101_scan_c231
  · exact P100_101_scan_c232
  · exact P100_101_scan_c233
  · exact P100_101_scan_c234
  · exact P100_101_scan_c235
  · exact P100_101_scan_c236
  · exact P100_101_scan_c237
  · exact P100_101_scan_c238
  · exact P100_101_scan_c239

end CFSG.LeanEval.Ore.Fi24S
