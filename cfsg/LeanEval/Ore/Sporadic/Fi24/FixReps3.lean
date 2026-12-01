module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked fixed-point counts of class representatives of `Fi24'` (chunk 3)

Each word is in the 26 chain letters; the count equals the value of the permutation character
`1_{Fi23}^{Fi24'}` at the class (see `classes.csv`).  Words found by `tools/classfind.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `12g`, 9 letters -/
theorem fix_12g : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 17, 4, 10, 1, 16, 22, 9, 7] 1 = true := by quickRfl

/-- class `12h`, 9 letters -/
theorem fix_12h : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 9, 9, 2, 20, 4, 23, 3, 0] 5 = true := by quickRfl

/-- class `12i`, 8 letters -/
theorem fix_12i : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 3, 12, 17, 11, 21, 17, 15] 0 = true := by quickRfl

/-- class `12k`, 9 letters -/
theorem fix_12k : fixOK (planeL CFSG.KD.Fi24Net.NW) [8, 19, 11, 7, 24, 22, 13, 10, 11] 2 = true := by quickRfl

/-- class `12l`, 9 letters -/
theorem fix_12l : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 16, 16, 2, 25, 20, 7, 16, 18] 4 = true := by quickRfl

/-- class `12m`, 8 letters -/
theorem fix_12m : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 17, 7, 18, 2, 8, 11, 9] 2 = true := by quickRfl

/-- class `13a`, 8 letters -/
theorem fix_13a : fixOK (planeL CFSG.KD.Fi24Net.NW) [4, 0, 17, 1, 18, 6, 18, 14] 6 = true := by quickRfl

/-- class `14a`, 8 letters -/
theorem fix_14a : fixOK (planeL CFSG.KD.Fi24Net.NW) [4, 8, 6, 13, 17, 20, 19, 1] 5 = true := by quickRfl

/-- class `14b`, 8 letters -/
theorem fix_14b : fixOK (planeL CFSG.KD.Fi24Net.NW) [0, 17, 17, 19, 25, 19, 10, 14] 0 = true := by quickRfl

/-- class `15a`, 9 letters -/
theorem fix_15a : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 12, 25, 23, 16, 11, 17, 14, 16] 15 = true := by quickRfl

/-- class `15b`, 9 letters -/
theorem fix_15b : fixOK (planeL CFSG.KD.Fi24Net.NW) [8, 13, 3, 22, 3, 6, 22, 12, 6] 0 = true := by quickRfl

/-- class `15c`, 8 letters -/
theorem fix_15c : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 14, 8, 19, 1, 1, 25, 10] 3 = true := by quickRfl

/-- class `16a`, 8 letters -/
theorem fix_16a : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 6, 13, 23, 0, 16, 7, 24] 2 = true := by quickRfl

/-- class `17a`, 8 letters -/
theorem fix_17a : fixOK (planeL CFSG.KD.Fi24Net.NW) [14, 15, 17, 7, 11, 7, 21, 7] 1 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
