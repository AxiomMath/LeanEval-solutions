module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_192
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_193
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_194
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_195
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_196
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_197
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_198
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_199
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_200
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_201
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_202
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_203
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_204
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_205
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_206
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_207
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_208
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_209
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_210
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_211
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_212
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_213
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_214
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_215
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_216
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_217
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_218
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_219
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_220
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_221
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_222
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_223
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_224
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_225
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_226
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_227
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_228
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_229
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_230
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_231
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_232
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_233
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_234
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_235
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_236
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_237
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_238
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_239
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_240
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_241
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_242
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_243
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_244
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_245
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_246
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_247
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_248
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_249
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_250
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_251
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_252
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_253
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_254
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93_255

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_35_93_3 : ∀ c, 192 ≤ c → c < 256 →
    ((((cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨35, by decide⟩ ⟨93, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_35_93_192
  · exact sc_35_93_193
  · exact sc_35_93_194
  · exact sc_35_93_195
  · exact sc_35_93_196
  · exact sc_35_93_197
  · exact sc_35_93_198
  · exact sc_35_93_199
  · exact sc_35_93_200
  · exact sc_35_93_201
  · exact sc_35_93_202
  · exact sc_35_93_203
  · exact sc_35_93_204
  · exact sc_35_93_205
  · exact sc_35_93_206
  · exact sc_35_93_207
  · exact sc_35_93_208
  · exact sc_35_93_209
  · exact sc_35_93_210
  · exact sc_35_93_211
  · exact sc_35_93_212
  · exact sc_35_93_213
  · exact sc_35_93_214
  · exact sc_35_93_215
  · exact sc_35_93_216
  · exact sc_35_93_217
  · exact sc_35_93_218
  · exact sc_35_93_219
  · exact sc_35_93_220
  · exact sc_35_93_221
  · exact sc_35_93_222
  · exact sc_35_93_223
  · exact sc_35_93_224
  · exact sc_35_93_225
  · exact sc_35_93_226
  · exact sc_35_93_227
  · exact sc_35_93_228
  · exact sc_35_93_229
  · exact sc_35_93_230
  · exact sc_35_93_231
  · exact sc_35_93_232
  · exact sc_35_93_233
  · exact sc_35_93_234
  · exact sc_35_93_235
  · exact sc_35_93_236
  · exact sc_35_93_237
  · exact sc_35_93_238
  · exact sc_35_93_239
  · exact sc_35_93_240
  · exact sc_35_93_241
  · exact sc_35_93_242
  · exact sc_35_93_243
  · exact sc_35_93_244
  · exact sc_35_93_245
  · exact sc_35_93_246
  · exact sc_35_93_247
  · exact sc_35_93_248
  · exact sc_35_93_249
  · exact sc_35_93_250
  · exact sc_35_93_251
  · exact sc_35_93_252
  · exact sc_35_93_253
  · exact sc_35_93_254
  · exact sc_35_93_255

end CFSG.LeanEval.Ore.Fi23S.Asm
