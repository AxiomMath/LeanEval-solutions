module

public import LeanEval.Ore.Lie.GLCore.Split2CTab7_0
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_1
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_2
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_3
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_4
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_5
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_6
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_7
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_8
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_9
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_10
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_11
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_12
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_13
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_14
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_15
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_16
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_17
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_18
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_19
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_20
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_21
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_22
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_23
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_24
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_25
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_26
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_27
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_28
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_29
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_30
public import LeanEval.Ore.Lie.GLCore.Split2CTab7_31

/-!
# split_two, regime C: the table claim for `N = 7`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

theorem htab7 : ∀ Lb ∈ allLists [false, true] 7 7, ∃ cert, certOk 7 (colsOfB Lb 7) cert = true := by
  intro L hL
  obtain ⟨i, hi, hLi⟩ := slices_cover _ 256 (by norm_num) L hL
  have hi' : i < 32 := by
    have hlen : (allLists [false, true] 7 7).length = 8192 := by decide +kernel
    rw [hlen] at hi
    omega
  interval_cases i
  · exact checkAll_sound 7 _ _ tab7_0_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_1_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_2_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_3_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_4_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_5_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_6_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_7_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_8_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_9_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_10_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_11_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_12_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_13_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_14_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_15_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_16_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_17_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_18_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_19_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_20_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_21_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_22_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_23_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_24_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_25_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_26_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_27_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_28_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_29_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_30_ok L hLi
  · exact checkAll_sound 7 _ _ tab7_31_ok L hLi

end CFSG.LeanEval.Ore.GLCore
