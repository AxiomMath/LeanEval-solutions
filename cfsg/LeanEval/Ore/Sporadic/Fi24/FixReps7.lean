module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 7)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `42b`, 8 letters -/
theorem fix_42b : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 2, 25, 17, 25, 8, 1, 21] 0 = true := by quickRfl

/-- class `42c`, 88 letters -/
theorem fix_42c : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21, 5, 2, 25, 17, 25, 8, 1, 21] 0 = true := by quickRfl

/-- class `45a`, 8 letters -/
theorem fix_45a : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 14, 9, 0, 13, 17, 20, 3] 0 = true := by quickRfl

/-- class `45b`, 16 letters -/
theorem fix_45b : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 14, 9, 0, 13, 17, 20, 3, 24, 14, 9, 0, 13, 17, 20, 3] 0 = true := by quickRfl

/-- class `60a`, 8 letters -/
theorem fix_60a : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 19, 12, 9, 0, 5, 6, 10] 1 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
