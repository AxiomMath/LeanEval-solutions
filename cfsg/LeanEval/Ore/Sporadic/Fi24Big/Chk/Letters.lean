module

public import LeanEval.Ore.Sporadic.Fi24Big.Net

public section

namespace CFSG.LeanEval.Ore.Fi24S

set_option maxRecDepth 100000

theorem chkL_0 : chkLetter 0 = true := by decide +kernel
theorem chkL_1 : chkLetter 1 = true := by decide +kernel
theorem chkL_2 : chkLetter 2 = true := by decide +kernel
theorem chkL_3 : chkLetter 3 = true := by decide +kernel
theorem chkL_4 : chkLetter 4 = true := by decide +kernel
theorem chkL_5 : chkLetter 5 = true := by decide +kernel
theorem chkL_6 : chkLetter 6 = true := by decide +kernel
theorem chkL_7 : chkLetter 7 = true := by decide +kernel
theorem chkL_8 : chkLetter 8 = true := by decide +kernel
theorem chkL_9 : chkLetter 9 = true := by decide +kernel
theorem chkL_10 : chkLetter 10 = true := by decide +kernel
theorem chkL_11 : chkLetter 11 = true := by decide +kernel
theorem chkL_12 : chkLetter 12 = true := by decide +kernel
theorem chkL_13 : chkLetter 13 = true := by decide +kernel
theorem chkL_14 : chkLetter 14 = true := by decide +kernel
theorem chkL_15 : chkLetter 15 = true := by decide +kernel
theorem chkL_16 : chkLetter 16 = true := by decide +kernel
theorem chkL_17 : chkLetter 17 = true := by decide +kernel
theorem chkL_18 : chkLetter 18 = true := by decide +kernel
theorem chkL_19 : chkLetter 19 = true := by decide +kernel
theorem chkL_20 : chkLetter 20 = true := by decide +kernel
theorem chkL_21 : chkLetter 21 = true := by decide +kernel
theorem chkL_22 : chkLetter 22 = true := by decide +kernel
theorem chkL_23 : chkLetter 23 = true := by decide +kernel
theorem chkL_24 : chkLetter 24 = true := by decide +kernel
theorem chkL_25 : chkLetter 25 = true := by decide +kernel

theorem chkLetters : ∀ l < 26, chkLetter l = true := by
  intro l hl
  interval_cases l
  · exact chkL_0
  · exact chkL_1
  · exact chkL_2
  · exact chkL_3
  · exact chkL_4
  · exact chkL_5
  · exact chkL_6
  · exact chkL_7
  · exact chkL_8
  · exact chkL_9
  · exact chkL_10
  · exact chkL_11
  · exact chkL_12
  · exact chkL_13
  · exact chkL_14
  · exact chkL_15
  · exact chkL_16
  · exact chkL_17
  · exact chkL_18
  · exact chkL_19
  · exact chkL_20
  · exact chkL_21
  · exact chkL_22
  · exact chkL_23
  · exact chkL_24
  · exact chkL_25

end CFSG.LeanEval.Ore.Fi24S
