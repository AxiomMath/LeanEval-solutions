module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineOrb2Chk0
public import LeanEval.Ore.Sporadic.B3B.NineOrb2Chk1
public import LeanEval.Ore.Sporadic.B3B.NineOrb2Chk2
public import LeanEval.Ore.Sporadic.B3B.NineOrb2Chk3
public import LeanEval.Ore.Sporadic.B3B.NineOrb2Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb2_full : ∀ i < orbN2, chkFull msConj orbTree2 orbN2 orbRc2 orbRi2 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) orb2_chk0 orb2_chk1) orb2_chk2) orb2_chk3) i (by omega) hi

end CFSG.LeanEval.Ore.B3B
