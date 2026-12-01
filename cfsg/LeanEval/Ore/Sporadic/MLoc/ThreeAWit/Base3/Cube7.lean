module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.Pairs
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3.Common

/-!
# Base lift of class 7: the chain word has order dividing 3 (base-point check, own file)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.YGroups CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.KC.Fi24FixP CFSG.KC.Fi24NetPt
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three CFSG.LeanEval.Ore.Fi24D
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.YGroups.Y443 CFSG.LeanEval.Ore.MWord
  CFSG.Monster.Generated CFSG.Monster.Griess

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem lt_b3_7 : ∀ l ∈ J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.yw, l < 26 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem cube_b3_7 :
    wordElt (J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.yw ++ J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.yw ++ J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.yw) = wordElt [] :=
  Fi24D.eq_of_ev (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- explicit conjugator word (GAP, `tools/c2b`-style `RepresentativeAction`) -/
@[expose] def cw_b3_7 : List ℕ := [ 20, 25, 13, 22, 17, 13, 14, 12, 14, 12, 12, 14, 12, 12, 12, 14, 14, 8, 8, 10, 10, 8, 10, 8, 8, 10, 8, 10, 8, 10, 8, 10, 6, 5, 6, 4, 6, 6, 6, 4, 4, 6, 4, 4, 6, 6, 4, 4, 6, 4, 6, 2, 6, 10, 22, 12, 22 ]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem cw_lt_b3_7 : ∀ l ∈ cw_b3_7, l < 26 := by decide +kernel

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem ev_b3_7 : ∀ t < 6, evS (cw_b3_7 ++ word 7 ++ invW cw_b3_7).reverse cb[t]! =
    evS (J3A.ychain CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.ThreeAWit.LiftB3_7.yw).reverse cb[t]! := by decide +kernel

end CFSG.LeanEval.Ore.M
