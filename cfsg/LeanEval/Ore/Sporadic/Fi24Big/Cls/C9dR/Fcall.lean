module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fc_win
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Defs

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem C9dR_fchk : (C9dR_F).all (fixChk C9dR_cs 3) = true :=
  all_of_cover _ _ ([(0, 40), (40, 40), (80, 40), (120, 40), (160, 40), (200, 40), (240, 40), (280, 40), (320, 40), (360, 40), (400, 40), (440, 40), (480, 40), (520, 40), (560, 40), (600, 40), (640, 40), (680, 40), (720, 40), (760, 40), (800, 40), (840, 40), (880, 40), (920, 40), (960, 40), (1000, 40), (1040, 40), (1080, 40), (1120, 40), (1160, 40), (1200, 40), (1240, 40), (1280, 40), (1320, 40), (1360, 40), (1400, 40), (1440, 40), (1480, 5)]) (by decide +kernel) C9dR_fc_win

end CFSG.LeanEval.Ore.Fi24S
