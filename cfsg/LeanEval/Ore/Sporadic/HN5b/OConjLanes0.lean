module

public import LeanEval.Ore.Sporadic.HN5b.OLane2
public import LeanEval.Ore.Sporadic.HN5b.OPos
public import LeanEval.Ore.Sporadic.HN5b.OConjChk

/-! Shard 0 of 7 of `lane_conj` (lanes 0..18). -/

public section

set_option maxRecDepth 400000

namespace HN5b

theorem lane_conj_0 :
    (List.range' 0 19).all (fun k => Om.lookWord (posW (cw ++ expandK xw ++ invWord cw)) (Om.laneS k) ==
      Om.lookWord (posW rep5bw) (Om.laneS k)) = true := by
  decide +kernel

end HN5b
