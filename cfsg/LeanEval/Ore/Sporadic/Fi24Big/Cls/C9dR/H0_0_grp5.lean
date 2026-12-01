module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_0_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_0_g5 : ∀ p ∈ [(22338, 45), (22383, 1), (22384, 66), (22450, 1), (22451, 1), (22452, 257), (22709, 1), (22710, 45), (22755, 1), (22756, 67), (22823, 1), (22824, 270), (23094, 220), (23314, 1), (23315, 60), (23375, 1), (23376, 58), (23434, 1), (23435, 269), (23704, 191), (23895, 1), (23896, 36), (23932, 1), (23933, 23), (23956, 1), (23957, 215), (24172, 1), (24173, 270), (24443, 125), (24568, 1), (24569, 273), (24842, 61), (24903, 1), (24904, 268), (25172, 212), (25384, 1), (25385, 244), (25629, 1), (25630, 274), (25904, 271)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 950)) [(false, 1, 36310)]) [(false, 2, 109736)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_0_c200
  · exact C9dR_h0_0_c201
  · exact C9dR_h0_0_c202
  · exact C9dR_h0_0_c203
  · exact C9dR_h0_0_c204
  · exact C9dR_h0_0_c205
  · exact C9dR_h0_0_c206
  · exact C9dR_h0_0_c207
  · exact C9dR_h0_0_c208
  · exact C9dR_h0_0_c209
  · exact C9dR_h0_0_c210
  · exact C9dR_h0_0_c211
  · exact C9dR_h0_0_c212
  · exact C9dR_h0_0_c213
  · exact C9dR_h0_0_c214
  · exact C9dR_h0_0_c215
  · exact C9dR_h0_0_c216
  · exact C9dR_h0_0_c217
  · exact C9dR_h0_0_c218
  · exact C9dR_h0_0_c219
  · exact C9dR_h0_0_c220
  · exact C9dR_h0_0_c221
  · exact C9dR_h0_0_c222
  · exact C9dR_h0_0_c223
  · exact C9dR_h0_0_c224
  · exact C9dR_h0_0_c225
  · exact C9dR_h0_0_c226
  · exact C9dR_h0_0_c227
  · exact C9dR_h0_0_c228
  · exact C9dR_h0_0_c229
  · exact C9dR_h0_0_c230
  · exact C9dR_h0_0_c231
  · exact C9dR_h0_0_c232
  · exact C9dR_h0_0_c233
  · exact C9dR_h0_0_c234
  · exact C9dR_h0_0_c235
  · exact C9dR_h0_0_c236
  · exact C9dR_h0_0_c237
  · exact C9dR_h0_0_c238
  · exact C9dR_h0_0_c239

end CFSG.LeanEval.Ore.Fi24S
