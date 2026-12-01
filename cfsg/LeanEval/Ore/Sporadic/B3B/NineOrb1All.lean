module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineOrb1Chk0
public import LeanEval.Ore.Sporadic.B3B.NineOrb1Chk1
public import LeanEval.Ore.Sporadic.B3B.NineOrb1Chk2
public import LeanEval.Ore.Sporadic.B3B.NineOrb1Chk3
public import LeanEval.Ore.Sporadic.B3B.NineOrb1Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb1_full : ∀ i < orbN1, chkFull msConj orbTree1 orbN1 orbRc1 orbRi1 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) orb1_chk0 orb1_chk1) orb1_chk2) orb1_chk3) i (by omega) hi

end CFSG.LeanEval.Ore.B3B
