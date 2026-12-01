module

public import LeanEval.Ore.Sporadic.B3B.NineOrb1Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb1_chk2 : chkRange (chkFull msConj orbTree1 orbN1 orbRc1 orbRi1) 1280 1920 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
