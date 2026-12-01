module

public import LeanEval.Ore.Sporadic.B3B.NineOrb3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb3_chk2 : chkRange (chkFull msConj orbTree3 orbN3 orbRc3 orbRi3) 1920 2880 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.B3B
