module

public import LeanEval.Ore.Sporadic.Fi24D.OrdChk0
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk1
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk2
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk3
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk4
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk5
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk6
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk7
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk8
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk9
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk10
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk11
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk12
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk13
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk14
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk15
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk16
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk17
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk18
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk19
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk20
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk21
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk22
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk23
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk24
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk25
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk26
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk27
public import LeanEval.Ore.Sporadic.Fi24D.OrdChk28
public import LeanEval.Ore.Sporadic.Fi24D.Tabs

/-!
# Fi24-D: element orders of the class representatives (kernel evaluation on the six chain base points)
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.Sporadic.Fi24 CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

/-- The representative `rep i` has order `ordT i`. -/
theorem rep_orderOf (i : Fin 108) : orderOf (rep i) = ordT i := by
  by_cases h0 : i.val < 16
  · exact ordChk_sound (OrdChk_0 i (by omega) h0)
  by_cases h1 : i.val < 28
  · exact ordChk_sound (OrdChk_1 i (by omega) h1)
  by_cases h2 : i.val < 37
  · exact ordChk_sound (OrdChk_2 i (by omega) h2)
  by_cases h3 : i.val < 44
  · exact ordChk_sound (OrdChk_3 i (by omega) h3)
  by_cases h4 : i.val < 51
  · exact ordChk_sound (OrdChk_4 i (by omega) h4)
  by_cases h5 : i.val < 57
  · exact ordChk_sound (OrdChk_5 i (by omega) h5)
  by_cases h6 : i.val < 63
  · exact ordChk_sound (OrdChk_6 i (by omega) h6)
  by_cases h7 : i.val < 65
  · exact ordChk_sound (OrdChk_7 i (by omega) h7)
  by_cases h8 : i.val < 66
  · exact ordChk_sound (OrdChk_8 i (by omega) h8)
  by_cases h9 : i.val < 70
  · exact ordChk_sound (OrdChk_9 i (by omega) h9)
  by_cases h10 : i.val < 73
  · exact ordChk_sound (OrdChk_10 i (by omega) h10)
  by_cases h11 : i.val < 77
  · exact ordChk_sound (OrdChk_11 i (by omega) h11)
  by_cases h12 : i.val < 81
  · exact ordChk_sound (OrdChk_12 i (by omega) h12)
  by_cases h13 : i.val < 82
  · exact ordChk_sound (OrdChk_13 i (by omega) h13)
  by_cases h14 : i.val < 85
  · exact ordChk_sound (OrdChk_14 i (by omega) h14)
  by_cases h15 : i.val < 88
  · exact ordChk_sound (OrdChk_15 i (by omega) h15)
  by_cases h16 : i.val < 90
  · exact ordChk_sound (OrdChk_16 i (by omega) h16)
  by_cases h17 : i.val < 92
  · exact ordChk_sound (OrdChk_17 i (by omega) h17)
  by_cases h18 : i.val < 93
  · exact ordChk_sound (OrdChk_18 i (by omega) h18)
  by_cases h19 : i.val < 95
  · exact ordChk_sound (OrdChk_19 i (by omega) h19)
  by_cases h20 : i.val < 97
  · exact ordChk_sound (OrdChk_20 i (by omega) h20)
  by_cases h21 : i.val < 100
  · exact ordChk_sound (OrdChk_21 i (by omega) h21)
  by_cases h22 : i.val < 101
  · exact ordChk_sound (OrdChk_22 i (by omega) h22)
  by_cases h23 : i.val < 102
  · exact ordChk_sound (OrdChk_23 i (by omega) h23)
  by_cases h24 : i.val < 104
  · exact ordChk_sound (OrdChk_24 i (by omega) h24)
  by_cases h25 : i.val < 105
  · exact ordChk_sound (OrdChk_25 i (by omega) h25)
  by_cases h26 : i.val < 106
  · exact ordChk_sound (OrdChk_26 i (by omega) h26)
  by_cases h27 : i.val < 107
  · exact ordChk_sound (OrdChk_27 i (by omega) h27)
  exact ordChk_sound (OrdChk_28 i (by omega) (by omega))

end CFSG.LeanEval.Ore.Fi24D
