module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 5)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `22a`, 8 letters -/
theorem fix_22a : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 11, 2, 8, 2, 24, 14, 2] 3 = true := by quickRfl

/-- class `23a`, 8 letters -/
theorem fix_23a : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 20, 23, 9, 3, 23, 10, 23] 1 = true := by quickRfl

/-- class `23b`, 40 letters -/
theorem fix_23b : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 20, 23, 9, 3, 23, 10, 23, 5, 20, 23, 9, 3, 23, 10, 23, 5, 20, 23, 9, 3, 23, 10, 23, 5, 20, 23, 9, 3, 23, 10, 23, 5, 20, 23, 9, 3, 23, 10, 23] 1 = true := by quickRfl

/-- class `24a`, 8 letters -/
theorem fix_24a : fixOK (planeL CFSG.KD.Fi24Net.NW) [4, 1, 8, 24, 3, 13, 2, 6] 6 = true := by quickRfl

/-- class `24b`, 8 letters -/
theorem fix_24b : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 12, 25, 17, 9, 17, 8, 22] 6 = true := by quickRfl

/-- class `24c`, 8 letters -/
theorem fix_24c : fixOK (planeL CFSG.KD.Fi24Net.NW) [19, 0, 25, 7, 20, 5, 17, 18] 0 = true := by quickRfl

/-- class `24e`, 8 letters -/
theorem fix_24e : fixOK (planeL CFSG.KD.Fi24Net.NW) [3, 14, 5, 21, 7, 5, 23, 3] 1 = true := by quickRfl

/-- class `24f`, 8 letters -/
theorem fix_24f : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 8, 3, 25, 19, 5, 11, 9] 0 = true := by quickRfl

/-- class `24g`, 40 letters -/
theorem fix_24g : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9, 7, 8, 3, 25, 19, 5, 11, 9] 0 = true := by quickRfl

/-- class `26a`, 8 letters -/
theorem fix_26a : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 0, 0, 0, 20, 17, 0, 12] 2 = true := by quickRfl

/-- class `27a`, 8 letters -/
theorem fix_27a : fixOK (planeL CFSG.KD.Fi24Net.NW) [4, 18, 25, 24, 2, 8, 3, 15] 3 = true := by quickRfl

/-- class `27b`, 8 letters -/
theorem fix_27b : fixOK (planeL CFSG.KD.Fi24Net.NW) [4, 14, 8, 15, 5, 14, 16, 1] 0 = true := by quickRfl

/-- class `28a`, 8 letters -/
theorem fix_28a : fixOK (planeL CFSG.KD.Fi24Net.NW) [25, 22, 16, 14, 7, 16, 20, 0] 1 = true := by quickRfl

/-- class `29a`, 8 letters -/
theorem fix_29a : fixOK (planeL CFSG.KD.Fi24Net.NW) [19, 22, 7, 21, 0, 19, 12, 10] 0 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
