module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcIv
public import LeanEval.Ore.Sporadic.M3B.Syl.HcScan

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

theorem scan_13 : scanC letMT Iv (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) 10 4
    (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT (preW 4 0 13)).1 13 = true := by
  decide +kernel

end CFSG.LeanEval.Ore.M3B
