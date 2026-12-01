module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 6)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `29b`, 16 letters -/
theorem fix_29b : fixOK (planeL CFSG.KD.Fi24Net.NW) [19, 22, 7, 21, 0, 19, 12, 10, 19, 22, 7, 21, 0, 19, 12, 10] 0 = true := by quickRfl

/-- class `30a`, 8 letters -/
theorem fix_30a : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 19, 23, 20, 8, 20, 7, 1] 3 = true := by quickRfl

/-- class `30b`, 8 letters -/
theorem fix_30b : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 8, 21, 14, 25, 25, 5, 17] 1 = true := by quickRfl

/-- class `33a`, 8 letters -/
theorem fix_33a : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 15, 16, 12, 18, 1, 15, 7] 0 = true := by quickRfl

/-- class `33b`, 40 letters -/
theorem fix_33b : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7, 18, 15, 16, 12, 18, 1, 15, 7] 0 = true := by quickRfl

/-- class `35a`, 8 letters -/
theorem fix_35a : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 6, 17, 17, 7, 12, 16, 11] 1 = true := by quickRfl

/-- class `36a`, 9 letters -/
theorem fix_36a : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 3, 15, 8, 9, 16, 24, 15, 8] 0 = true := by quickRfl

/-- class `36c`, 8 letters -/
theorem fix_36c : fixOK (planeL CFSG.KD.Fi24Net.NW) [23, 0, 17, 9, 21, 24, 23, 20] 3 = true := by quickRfl

/-- class `36d`, 8 letters -/
theorem fix_36d : fixOK (planeL CFSG.KD.Fi24Net.NW) [23, 25, 12, 13, 21, 5, 11, 17] 1 = true := by quickRfl

/-- class `39a`, 8 letters -/
theorem fix_39a : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 22, 9, 14, 22, 10, 15, 15] 3 = true := by quickRfl

/-- class `39b`, 16 letters -/
theorem fix_39b : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 22, 9, 14, 22, 10, 15, 15, 20, 22, 9, 14, 22, 10, 15, 15] 3 = true := by quickRfl

/-- class `39c`, 8 letters -/
theorem fix_39c : fixOK (planeL CFSG.KD.Fi24Net.NW) [0, 12, 25, 23, 16, 25, 4, 16] 0 = true := by quickRfl

/-- class `39d`, 16 letters -/
theorem fix_39d : fixOK (planeL CFSG.KD.Fi24Net.NW) [0, 12, 25, 23, 16, 25, 4, 16, 0, 12, 25, 23, 16, 25, 4, 16] 0 = true := by quickRfl

/-- class `42a`, 8 letters -/
theorem fix_42a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 14, 8, 23, 25, 7, 18, 3] 2 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
