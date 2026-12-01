module

public import LeanEval.Ore.Sporadic.B3B.NineGlue

public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk0
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk1
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk2
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk3
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk4
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk5
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk6
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Chk7
public import LeanEval.Ore.Sporadic.B3B.NineOrb3Data

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem orb3_full : ∀ i < orbN3, chkFull msConj orbTree3 orbN3 orbRc3 orbRi3 i = true := by
  intro i hi
  exact chkRange_spec (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) (chkRange_append (by omega) (by omega) orb3_chk0 orb3_chk1) orb3_chk2) orb3_chk3) orb3_chk4) orb3_chk5) orb3_chk6) orb3_chk7) i (by omega) hi

end CFSG.LeanEval.Ore.B3B
