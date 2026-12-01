module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C36bH.Defs
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C36bH_fchk_c11 : (((C36bH_F).drop 440).take 40).all (fixChk C36bH_cs 18) = true := by decide +kernel

end CFSG.LeanEval.Ore.Fi24S
