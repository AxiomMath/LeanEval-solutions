module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 1)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `6c`, 18 letters -/
theorem fix_6c : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 17, 4, 10, 1, 16, 22, 9, 7, 21, 17, 4, 10, 1, 16, 22, 9, 7] 29 = true := by quickRfl

/-- class `6d`, 9 letters -/
theorem fix_6d : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 15, 22, 14, 20, 15, 17, 22, 14] 72 = true := by quickRfl

/-- class `6e`, 9 letters -/
theorem fix_6e : fixOK (planeL CFSG.KD.Fi24Net.NW) [1, 0, 11, 12, 14, 25, 13, 24, 15] 45 = true := by quickRfl

/-- class `6f`, 18 letters -/
theorem fix_6f : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 16, 16, 2, 25, 20, 7, 16, 18, 16, 16, 16, 2, 25, 20, 7, 16, 18] 38 = true := by quickRfl

/-- class `6g`, 9 letters -/
theorem fix_6g : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 6, 8, 16, 18, 13, 9, 23, 19] 2 = true := by quickRfl

/-- class `6h`, 9 letters -/
theorem fix_6h : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 9, 16, 8, 25, 21, 22, 13, 15] 18 = true := by quickRfl

/-- class `6i`, 18 letters -/
theorem fix_6i : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 13, 8, 10, 18, 12, 9, 20, 22, 5, 13, 8, 10, 18, 12, 9, 20, 22] 18 = true := by quickRfl

/-- class `6k`, 9 letters -/
theorem fix_6k : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 25, 5, 24, 13, 23, 6, 11, 0] 0 = true := by quickRfl

/-- class `7a`, 11 letters -/
theorem fix_7a : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 21, 22, 10, 17, 25, 12, 13, 14, 10, 19] 21 = true := by quickRfl

/-- class `7b`, 8 letters -/
theorem fix_7b : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 3, 24, 5, 16, 12, 11, 15] 0 = true := by quickRfl

/-- class `8a`, 9 letters -/
theorem fix_8a : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 13, 9, 20, 14, 21, 11, 24, 22] 12 = true := by quickRfl

/-- class `8b`, 9 letters -/
theorem fix_8b : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 7, 5, 15, 19, 8, 17, 13, 22] 4 = true := by quickRfl

/-- class `8c`, 9 letters -/
theorem fix_8c : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 15, 20, 19, 0, 15, 20, 18, 6] 0 = true := by quickRfl

/-- class `9a`, 9 letters -/
theorem fix_9a : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 20, 14, 14, 20, 14, 14, 18, 25] 27 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
