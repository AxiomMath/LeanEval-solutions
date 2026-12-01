module

public import LeanEval.Ore.Sporadic.HN5b.OTsel
public import LeanEval.Ore.Sporadic.HN5b.ONetA
public import LeanEval.Ore.Sporadic.HN5b.ONetB
public import LeanEval.Ore.Sporadic.HN5b.ONetT
public import LeanEval.Ore.Sporadic.HN5b.ODataT
public import LeanEval.Ore.Sporadic.HN5b.OChk

public section

namespace Om

open FixKit

theorem netA_ok : netChkK 21 1539000 32 Om.alpha 0 NA0 = true := by decide +kernel
theorem netB_ok : netChkK 21 1539000 32 Om.beta 0 NB0 = true := by decide +kernel
theorem netT_ok : netChkK 21 1539000 32 Om.tau 0 NT0 = true := by decide +kernel

theorem reach_ok : reachOK 2097152 21 (CFSG.KC.YModel.netRev 21 NA0) (CFSG.KC.YModel.netRev 21 NB0) 61 1539000 = true := by
  decide +kernel

theorem sort_ok : sortOK 2097152 21 NT0 (ystack 2097152 KcT 63) 63 1539000 = true := by
  decide +kernel

end Om
