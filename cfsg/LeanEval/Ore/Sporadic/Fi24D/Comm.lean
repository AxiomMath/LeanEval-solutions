module

public import LeanEval.Ore.Sporadic.Fi24D.CommChk0
public import LeanEval.Ore.Sporadic.Fi24D.CommChk1
public import LeanEval.Ore.Sporadic.Fi24D.CommChk2
public import LeanEval.Ore.Sporadic.Fi24D.CommChk3
public import LeanEval.Ore.Sporadic.Fi24D.CommChk4
public import LeanEval.Ore.Sporadic.Fi24D.CommChk5
public import LeanEval.Ore.Sporadic.Fi24D.CommChk6
public import LeanEval.Ore.Sporadic.Fi24D.Tabs

/-!
# Fi24-D: commutator witnesses: every class representative is a commutator (proved by kernel evaluation on the six chain base points)
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

/-- Every class representative `rep i` of `J` is a commutator. -/
theorem rep_comm (i : Fin 108) : rep i ∈ commutatorSet J := by
  by_cases h0 : i.val < 18
  · exact commChk_sound (CommChk_0 i (by omega) h0)
  by_cases h1 : i.val < 35
  · exact commChk_sound (CommChk_1 i (by omega) h1)
  by_cases h2 : i.val < 53
  · exact commChk_sound (CommChk_2 i (by omega) h2)
  by_cases h3 : i.val < 71
  · exact commChk_sound (CommChk_3 i (by omega) h3)
  by_cases h4 : i.val < 87
  · exact commChk_sound (CommChk_4 i (by omega) h4)
  by_cases h5 : i.val < 103
  · exact commChk_sound (CommChk_5 i (by omega) h5)
  exact commChk_sound (CommChk_6 i (by omega) (by omega))

end CFSG.LeanEval.Ore.Fi24D
