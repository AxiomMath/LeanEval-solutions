module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 2)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `9b`, 9 letters -/
theorem fix_9b : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 10, 12, 17, 25, 7, 23, 21, 23] 45 = true := by quickRfl

/-- class `9c`, 9 letters -/
theorem fix_9c : fixOK (planeL CFSG.KD.Fi24Net.NW) [14, 17, 9, 22, 14, 10, 11, 12, 10] 36 = true := by quickRfl

/-- class `9d`, 24 letters -/
theorem fix_9d : fixOK (planeL CFSG.KD.Fi24Net.NW) [4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1] 0 = true := by quickRfl

/-- class `9e`, 9 letters -/
theorem fix_9e : fixOK (planeL CFSG.KD.Fi24Net.NW) [19, 15, 16, 23, 18, 24, 13, 19, 19] 9 = true := by quickRfl

/-- class `9f`, 8 letters -/
theorem fix_9f : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 11, 14, 8, 21, 17, 19, 23] 6 = true := by quickRfl

/-- class `10a`, 8 letters -/
theorem fix_10a : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 10, 24, 15, 6, 22, 15, 12] 12 = true := by quickRfl

/-- class `10b`, 9 letters -/
theorem fix_10b : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 19, 5, 5, 14, 18, 25, 13, 5] 4 = true := by quickRfl

/-- class `11a`, 8 letters -/
theorem fix_11a : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 19, 25, 21, 17, 23, 22, 6] 3 = true := by quickRfl

/-- class `12a`, 9 letters -/
theorem fix_12a : fixOK (planeL CFSG.KD.Fi24Net.NW) [14, 24, 16, 9, 8, 12, 11, 18, 8] 36 = true := by quickRfl

/-- class `12b`, 9 letters -/
theorem fix_12b : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 22, 21, 8, 20, 17, 10, 11, 16] 21 = true := by quickRfl

/-- class `12c`, 16 letters -/
theorem fix_12c : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 12, 25, 17, 9, 17, 8, 22, 13, 12, 25, 17, 9, 17, 8, 22] 12 = true := by quickRfl

/-- class `12d`, 8 letters -/
theorem fix_12d : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 12, 10, 19, 18, 23, 22, 23] 16 = true := by quickRfl

/-- class `12e`, 9 letters -/
theorem fix_12e : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 13, 8, 10, 18, 12, 9, 20, 22] 6 = true := by quickRfl

/-- class `12f`, 8 letters -/
theorem fix_12f : fixOK (planeL CFSG.KD.Fi24Net.NW) [11, 8, 25, 22, 13, 21, 17, 9] 18 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
