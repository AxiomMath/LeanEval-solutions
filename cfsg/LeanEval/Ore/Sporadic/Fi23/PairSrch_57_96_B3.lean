module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_192
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_193
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_194
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_195
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_196
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_197
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_198
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_199
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_200
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_201
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_202
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_203
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_204
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_205
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_206
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_207
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_208
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_209
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_210
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_211
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_212
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_213
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_214
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_215
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_216
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_217
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_218
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_219
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_220
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_221
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_222
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_223
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_224
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_225
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_226
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_227
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_228
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_229
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_230
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_231
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_232
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_233
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_234
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_235
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_236
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_237
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_238
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_239
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_240
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_241
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_242
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_243
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_244
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_245
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_246
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_247
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_248
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_249
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_250
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_251
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_252
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_253
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_254
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96_255

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

theorem blk_57_96_3 : ∀ c, 192 ≤ c → c < 256 →
    ((((cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).Ts 0 []).drop (10 * c)).take 10).all
    (fun t => (cfgP ⟨57, by decide⟩ ⟨96, by decide⟩).subT 5 0 [] t == 0) = true := by
  intro c h1 h2
  interval_cases c
  · exact sc_57_96_192
  · exact sc_57_96_193
  · exact sc_57_96_194
  · exact sc_57_96_195
  · exact sc_57_96_196
  · exact sc_57_96_197
  · exact sc_57_96_198
  · exact sc_57_96_199
  · exact sc_57_96_200
  · exact sc_57_96_201
  · exact sc_57_96_202
  · exact sc_57_96_203
  · exact sc_57_96_204
  · exact sc_57_96_205
  · exact sc_57_96_206
  · exact sc_57_96_207
  · exact sc_57_96_208
  · exact sc_57_96_209
  · exact sc_57_96_210
  · exact sc_57_96_211
  · exact sc_57_96_212
  · exact sc_57_96_213
  · exact sc_57_96_214
  · exact sc_57_96_215
  · exact sc_57_96_216
  · exact sc_57_96_217
  · exact sc_57_96_218
  · exact sc_57_96_219
  · exact sc_57_96_220
  · exact sc_57_96_221
  · exact sc_57_96_222
  · exact sc_57_96_223
  · exact sc_57_96_224
  · exact sc_57_96_225
  · exact sc_57_96_226
  · exact sc_57_96_227
  · exact sc_57_96_228
  · exact sc_57_96_229
  · exact sc_57_96_230
  · exact sc_57_96_231
  · exact sc_57_96_232
  · exact sc_57_96_233
  · exact sc_57_96_234
  · exact sc_57_96_235
  · exact sc_57_96_236
  · exact sc_57_96_237
  · exact sc_57_96_238
  · exact sc_57_96_239
  · exact sc_57_96_240
  · exact sc_57_96_241
  · exact sc_57_96_242
  · exact sc_57_96_243
  · exact sc_57_96_244
  · exact sc_57_96_245
  · exact sc_57_96_246
  · exact sc_57_96_247
  · exact sc_57_96_248
  · exact sc_57_96_249
  · exact sc_57_96_250
  · exact sc_57_96_251
  · exact sc_57_96_252
  · exact sc_57_96_253
  · exact sc_57_96_254
  · exact sc_57_96_255

end CFSG.LeanEval.Ore.Fi23S.Asm
