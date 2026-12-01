module

public import LeanEval.Ore.Sporadic.B3B.NineOrb2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb2_chk0 : chkRange (chkFull msConj orbTree2 orbN2 orbRc2 orbRi2) 0 240 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
