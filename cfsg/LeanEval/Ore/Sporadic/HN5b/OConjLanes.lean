module

public import LeanEval.Ore.Sporadic.HN5b.OLane2
public import LeanEval.Ore.Sporadic.HN5b.OPos
public import LeanEval.Ore.Sporadic.HN5b.OConjChk
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes0
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes1
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes2
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes3
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes4
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes5
public import LeanEval.Ore.Sporadic.HN5b.OConjLanes6

/-! Kernel checks for `x_conj`: the conjugate of `kev xw` and `ev rep5bw` agree on the 133 basis lanes. -/

public section

set_option maxRecDepth 400000

namespace HN5b

theorem laneS_lt : (List.range 133).all (fun k => Nat.blt (Om.laneS k) 1539000) = true := by
  decide +kernel

theorem lane_conj :
    (List.range 133).all (fun k => Om.lookWord (posW (cw ++ expandK xw ++ invWord cw)) (Om.laneS k) ==
      Om.lookWord (posW rep5bw) (Om.laneS k)) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.1 hk
  have h : ∀ j < 7, ∀ k ∈ List.range' (19*j) 19, (Om.lookWord (posW (cw ++ expandK xw ++ invWord cw)) (Om.laneS k) ==
      Om.lookWord (posW rep5bw) (Om.laneS k)) = true := by
    intro j hj
    rw [← List.all_eq_true]
    interval_cases j
    · exact lane_conj_0
    · exact lane_conj_1
    · exact lane_conj_2
    · exact lane_conj_3
    · exact lane_conj_4
    · exact lane_conj_5
    · exact lane_conj_6
  exact h (k / 19) (by omega) k (List.mem_range'.2 ⟨k % 19, by omega, by omega⟩)

end HN5b
