module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_400
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_401
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_402
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_403
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_404
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_405
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_406
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_407
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_408
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_409
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_410
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_411
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_412
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_413
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_414
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_415
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_416
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_417
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_418
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_419
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_420
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_421
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_422
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C24f.L0_423

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C24f_lv0_g10 : ∀ j, 400 ≤ j → j < 424 → (((C24f_cfg.Ts 0 C24f_cfg.E.idC).drop (j * 725)).take 725).all (okT C24f_cfg (C24f_A 0) 0) = true := by
  intro j h1 h2
  interval_cases j
  · exact C24f_lv0_c400
  · exact C24f_lv0_c401
  · exact C24f_lv0_c402
  · exact C24f_lv0_c403
  · exact C24f_lv0_c404
  · exact C24f_lv0_c405
  · exact C24f_lv0_c406
  · exact C24f_lv0_c407
  · exact C24f_lv0_c408
  · exact C24f_lv0_c409
  · exact C24f_lv0_c410
  · exact C24f_lv0_c411
  · exact C24f_lv0_c412
  · exact C24f_lv0_c413
  · exact C24f_lv0_c414
  · exact C24f_lv0_c415
  · exact C24f_lv0_c416
  · exact C24f_lv0_c417
  · exact C24f_lv0_c418
  · exact C24f_lv0_c419
  · exact C24f_lv0_c420
  · exact C24f_lv0_c421
  · exact C24f_lv0_c422
  · exact C24f_lv0_c423

end CFSG.LeanEval.Ore.Fi24S
