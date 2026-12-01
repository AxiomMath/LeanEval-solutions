module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_320
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_321
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_322
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_323
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_324
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_325
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_326
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_327
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_328
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_329
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_330
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_331
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_332
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_333
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_334
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_335
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_336
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_337
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_338
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_339
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_340
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.A3_341

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_a3_g8 : ∀ p ∈ [(87532, 274), (87806, 274), (88080, 272), (88352, 272), (88624, 278), (88902, 273), (89175, 273), (89448, 271), (89719, 272), (89991, 274), (90265, 274), (90539, 271), (90810, 276), (91086, 270), (91356, 273), (91629, 274), (91903, 276), (92179, 271), (92450, 276), (92726, 273), (92999, 274), (93273, 39)], (((C9dR_cfg.Ts 3 C9dR_cfg.E.idC).drop p.1).take p.2).all (clsTo C9dR_cfg (C9dR_A 3) (C9dR_V 3) 3) = true := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C9dR_a3_c320
  · exact C9dR_a3_c321
  · exact C9dR_a3_c322
  · exact C9dR_a3_c323
  · exact C9dR_a3_c324
  · exact C9dR_a3_c325
  · exact C9dR_a3_c326
  · exact C9dR_a3_c327
  · exact C9dR_a3_c328
  · exact C9dR_a3_c329
  · exact C9dR_a3_c330
  · exact C9dR_a3_c331
  · exact C9dR_a3_c332
  · exact C9dR_a3_c333
  · exact C9dR_a3_c334
  · exact C9dR_a3_c335
  · exact C9dR_a3_c336
  · exact C9dR_a3_c337
  · exact C9dR_a3_c338
  · exact C9dR_a3_c339
  · exact C9dR_a3_c340
  · exact C9dR_a3_c341

end CFSG.LeanEval.Ore.Fi24S
