module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_fc_c25 : (((C9dR_F).drop 1000).take 40).all (fixChk C9dR_cs 3) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.Fi24S
