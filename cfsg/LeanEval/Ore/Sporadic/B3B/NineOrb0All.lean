module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineOrb0Chk0
public import LeanEval.Ore.Sporadic.B3B.NineOrb0Chk1
public import LeanEval.Ore.Sporadic.B3B.NineOrb0Chk2
public import LeanEval.Ore.Sporadic.B3B.NineOrb0Chk3
public import LeanEval.Ore.Sporadic.B3B.NineOrb0Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb0_full : ∀ i < orbN0, chkFull msConj orbTree0 orbN0 orbRc0 orbRi0 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) orb0_chk0 orb0_chk1) orb0_chk2) orb0_chk3) i (by omega) hi

end CFSG.LeanEval.Ore.B3B
