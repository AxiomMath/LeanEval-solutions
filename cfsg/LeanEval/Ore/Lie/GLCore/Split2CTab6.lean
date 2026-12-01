module

public import LeanEval.Ore.Lie.GLCore.Split2CTab6_0
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_1
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_2
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_3
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_4
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_5
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_6
public import LeanEval.Ore.Lie.GLCore.Split2CTab6_7

/-!
# split_two, regime C: the table claim for `N = 6`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

theorem htab6 : ∀ Lb ∈ allLists [false, true] 6 6, ∃ cert, certOk 6 (colsOfB Lb 6) cert = true := by
  intro L hL
  obtain ⟨i, hi, hLi⟩ := slices_cover _ 256 (by norm_num) L hL
  have hi' : i < 8 := by
    have hlen : (allLists [false, true] 6 6).length = 2048 := by decide +kernel
    rw [hlen] at hi
    omega
  interval_cases i
  · exact checkAll_sound 6 _ _ tab6_0_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_1_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_2_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_3_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_4_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_5_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_6_ok L hLi
  · exact checkAll_sound 6 _ _ tab6_7_ok L hLi

end CFSG.LeanEval.Ore.GLCore
