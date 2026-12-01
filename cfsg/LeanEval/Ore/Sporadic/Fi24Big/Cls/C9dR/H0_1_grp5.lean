module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_200
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_201
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_202
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_203
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_204
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_205
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_206
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_207
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_208
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_209
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_210
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_211
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_212
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_213
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_214
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_215
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_216
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_217
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_218
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_219
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_220
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_221
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_222
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_223
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_224
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_225
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_226
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_227
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_228
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_229
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_230
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_231
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_232
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_233
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_234
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_235
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_236
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_237
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_238
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_239

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g5 : ∀ p ∈ [(54816, 276), (55092, 270), (55362, 276), (55638, 271), (55909, 277), (56186, 254), (56440, 278), (56718, 277), (56995, 279), (57274, 276), (57550, 276), (57826, 265), (58091, 276), (58367, 273), (58640, 279), (58919, 274), (59193, 279), (59472, 266), (59738, 273), (60011, 273), (60284, 275), (60559, 270), (60829, 272), (61101, 278), (61379, 274), (61653, 271), (61924, 274), (62198, 265), (62463, 275), (62738, 277), (63015, 278), (63293, 274), (63567, 274), (63841, 271), (64112, 271), (64383, 273), (64656, 272), (64928, 273), (65201, 267), (65468, 275)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c200
  · exact C9dR_h0_1_c201
  · exact C9dR_h0_1_c202
  · exact C9dR_h0_1_c203
  · exact C9dR_h0_1_c204
  · exact C9dR_h0_1_c205
  · exact C9dR_h0_1_c206
  · exact C9dR_h0_1_c207
  · exact C9dR_h0_1_c208
  · exact C9dR_h0_1_c209
  · exact C9dR_h0_1_c210
  · exact C9dR_h0_1_c211
  · exact C9dR_h0_1_c212
  · exact C9dR_h0_1_c213
  · exact C9dR_h0_1_c214
  · exact C9dR_h0_1_c215
  · exact C9dR_h0_1_c216
  · exact C9dR_h0_1_c217
  · exact C9dR_h0_1_c218
  · exact C9dR_h0_1_c219
  · exact C9dR_h0_1_c220
  · exact C9dR_h0_1_c221
  · exact C9dR_h0_1_c222
  · exact C9dR_h0_1_c223
  · exact C9dR_h0_1_c224
  · exact C9dR_h0_1_c225
  · exact C9dR_h0_1_c226
  · exact C9dR_h0_1_c227
  · exact C9dR_h0_1_c228
  · exact C9dR_h0_1_c229
  · exact C9dR_h0_1_c230
  · exact C9dR_h0_1_c231
  · exact C9dR_h0_1_c232
  · exact C9dR_h0_1_c233
  · exact C9dR_h0_1_c234
  · exact C9dR_h0_1_c235
  · exact C9dR_h0_1_c236
  · exact C9dR_h0_1_c237
  · exact C9dR_h0_1_c238
  · exact C9dR_h0_1_c239

end CFSG.LeanEval.Ore.Fi24S
