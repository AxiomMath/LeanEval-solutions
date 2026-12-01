module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 4)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `18a`, 8 letters -/
theorem fix_18a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 16, 13, 16, 21, 6, 9, 9] 12 = true := by quickRfl

/-- class `18b`, 8 letters -/
theorem fix_18b : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 25, 16, 18, 20, 9, 12, 8] 8 = true := by quickRfl

/-- class `18c`, 9 letters -/
theorem fix_18c : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 4, 20, 13, 18, 20, 8, 14, 15] 3 = true := by quickRfl

/-- class `18d`, 8 letters -/
theorem fix_18d : fixOK (planeL CFSG.KD.Fi24Net.NW) [14, 22, 16, 21, 13, 17, 7, 20] 5 = true := by quickRfl

/-- class `18e`, 8 letters -/
theorem fix_18e : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 6, 16, 13, 15, 11, 13, 11] 3 = true := by quickRfl

/-- class `18f`, 8 letters -/
theorem fix_18f : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 25, 17, 6, 25, 24, 19, 10] 2 = true := by quickRfl

/-- class `18g`, 8 letters -/
theorem fix_18g : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 14, 15, 20, 12, 25, 6, 3] 0 = true := by quickRfl

/-- class `18h`, 40 letters -/
theorem fix_18h : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3] 0 = true := by quickRfl

/-- class `20a`, 8 letters -/
theorem fix_20a : fixOK (planeL CFSG.KD.Fi24Net.NW) [23, 23, 16, 6, 14, 19, 16, 13] 4 = true := by quickRfl

/-- class `20b`, 8 letters -/
theorem fix_20b : fixOK (planeL CFSG.KD.Fi24Net.NW) [2, 23, 2, 0, 20, 0, 9, 24] 0 = true := by quickRfl

/-- class `21a`, 8 letters -/
theorem fix_21a : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 5, 17, 6, 8, 24, 10, 19] 6 = true := by quickRfl

/-- class `21b`, 8 letters -/
theorem fix_21b : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 0, 12, 13, 19, 24, 24, 0] 0 = true := by quickRfl

/-- class `21c`, 8 letters -/
theorem fix_21c : fixOK (planeL CFSG.KD.Fi24Net.NW) [6, 16, 6, 7, 10, 8, 2, 2] 0 = true := by quickRfl

/-- class `21d`, 16 letters -/
theorem fix_21d : fixOK (planeL CFSG.KD.Fi24Net.NW) [6, 16, 6, 7, 10, 8, 2, 2, 6, 16, 6, 7, 10, 8, 2, 2] 0 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
