module

public import LeanEval.Ore.Sporadic.HN5b.OLane2
public import LeanEval.Ore.Sporadic.HN5b.OPos
public import LeanEval.Ore.Sporadic.HN5b.OConjChk

/-! Shard 2 of 7 of `lane_conj` (lanes 38..56). -/

public section

set_option maxRecDepth 400000

namespace HN5b

theorem lane_conj_2 :
    (List.range' 38 19).all (fun k => Om.lookWord (posW (cw ++ expandK xw ++ invWord cw)) (Om.laneS k) ==
      Om.lookWord (posW rep5bw) (Om.laneS k)) = true := by
  decide +kernel

end HN5b
