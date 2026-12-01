module

public import LeanEval.Ore.Sporadic.B3B.NineOrb0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb0_chk2 : chkRange (chkFull msConj orbTree0 orbN0 orbRc0 orbRi0) 1280 1920 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
