module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 0)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `1a`, 0 letters -/
theorem fix_1a : fixOK (planeL CFSG.KD.Fi24Net.NW) [] 306936 = true := by quickRfl

/-- class `2a`, 27 letters -/
theorem fix_2a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 6, 8, 16, 18, 13, 9, 23, 19, 22, 6, 8, 16, 18, 13, 9, 23, 19, 22, 6, 8, 16, 18, 13, 9, 23, 19] 3512 = true := by quickRfl

/-- class `2b`, 27 letters -/
theorem fix_2b : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 9, 16, 8, 25, 21, 22, 13, 15, 17, 9, 16, 8, 25, 21, 22, 13, 15, 17, 9, 16, 8, 25, 21, 22, 13, 15] 504 = true := by quickRfl

/-- class `3a`, 9 letters -/
theorem fix_3a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 18, 25, 21, 17, 16, 11, 10, 21] 3240 = true := by quickRfl

/-- class `3b`, 18 letters -/
theorem fix_3b : fixOK (planeL CFSG.KD.Fi24Net.NW) [1, 0, 11, 12, 14, 25, 13, 24, 15, 1, 0, 11, 12, 14, 25, 13, 24, 15] 1485 = true := by quickRfl

/-- class `3c`, 18 letters -/
theorem fix_3c : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 15, 13, 2, 11, 10, 0, 0, 3, 16, 15, 13, 2, 11, 10, 0, 0, 3] 378 = true := by quickRfl

/-- class `3d`, 9 letters -/
theorem fix_3d : fixOK (planeL CFSG.KD.Fi24Net.NW) [25, 15, 18, 13, 15, 12, 25, 14, 14] 162 = true := by quickRfl

/-- class `3e`, 9 letters -/
theorem fix_3e : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 2, 19, 18, 23, 1, 8, 9, 0] 0 = true := by quickRfl

/-- class `4a`, 18 letters -/
theorem fix_4a : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 13, 9, 20, 14, 21, 11, 24, 22, 9, 13, 9, 20, 14, 21, 11, 24, 22] 120 = true := by quickRfl

/-- class `4b`, 24 letters -/
theorem fix_4b : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 12, 10, 19, 18, 23, 22, 23, 13, 12, 10, 19, 18, 23, 22, 23, 13, 12, 10, 19, 18, 23, 22, 23] 64 = true := by quickRfl

/-- class `4c`, 18 letters -/
theorem fix_4c : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 7, 5, 15, 19, 8, 17, 13, 22, 12, 7, 5, 15, 19, 8, 17, 13, 22] 8 = true := by quickRfl

/-- class `5a`, 16 letters -/
theorem fix_5a : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 10, 24, 15, 6, 22, 15, 12, 13, 10, 24, 15, 6, 22, 15, 12] 36 = true := by quickRfl

/-- class `6a`, 16 letters -/
theorem fix_6a : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 12, 10, 19, 18, 23, 22, 23, 13, 12, 10, 19, 18, 23, 22, 23] 128 = true := by quickRfl

/-- class `6b`, 9 letters -/
theorem fix_6b : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 15, 13, 2, 11, 10, 0, 0, 3] 126 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
