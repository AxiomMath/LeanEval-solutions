module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_321
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_322
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_323
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_324
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_325
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_326
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_327
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_328
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_330
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_331
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_332
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_333
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_334
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_336
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_337
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_338
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_339
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_340
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.H0_1_341

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_h0_1_g8 : ∀ p ∈ [(87555, 261), (87816, 270), (88086, 274), (88360, 272), (88632, 270), (88902, 270), (89172, 263), (89435, 268), (89703, 274), (89977, 274), (90251, 271), (90522, 269), (90791, 281), (91072, 282), (91354, 273), (91627, 280), (91907, 277), (92184, 276), (92460, 274), (92734, 268), (93002, 271), (93273, 39)], (((C9dR_cfg.Ts 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)])).drop p.1).take p.2).all ((fun t => C9dR_cfg.subT 2 3 (C9dR_cfg.E.mc (C9dR_cfg.E.mc (C9dR_cfg.E.mc C9dR_cfg.E.idC (repT 0 3484)) [(false, 1, 185025)]) [(false, 2, 30046)]) t == 0)) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_h0_1_c320
  · exact C9dR_h0_1_c321
  · exact C9dR_h0_1_c322
  · exact C9dR_h0_1_c323
  · exact C9dR_h0_1_c324
  · exact C9dR_h0_1_c325
  · exact C9dR_h0_1_c326
  · exact C9dR_h0_1_c327
  · exact C9dR_h0_1_c328
  · exact C9dR_h0_1_c329
  · exact C9dR_h0_1_c330
  · exact C9dR_h0_1_c331
  · exact C9dR_h0_1_c332
  · exact C9dR_h0_1_c333
  · exact C9dR_h0_1_c334
  · exact C9dR_h0_1_c335
  · exact C9dR_h0_1_c336
  · exact C9dR_h0_1_c337
  · exact C9dR_h0_1_c338
  · exact C9dR_h0_1_c339
  · exact C9dR_h0_1_c340
  · exact C9dR_h0_1_c341

end CFSG.LeanEval.Ore.Fi24S
