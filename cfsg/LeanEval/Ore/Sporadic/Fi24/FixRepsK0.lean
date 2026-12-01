module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked Fix counts of the `K`-word class representatives (`FusionData`), chunk 0
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `2a` -/
theorem fixK_2a : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 17, 15, 19, 15, 12, 16, 17, 15, 19, 15, 12, 16, 17, 15, 19, 15, 12] 3512 = true := by quickRfl

/-- class `2b` -/
theorem fixK_2b : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 20, 21, 21, 23, 20] 504 = true := by quickRfl

/-- class `3a` -/
theorem fixK_3a : fixOK (planeL CFSG.KD.Fi24Net.NW) [25, 24, 22, 25, 23] 3240 = true := by quickRfl

/-- class `3b` -/
theorem fixK_3b : fixOK (planeL CFSG.KD.Fi24Net.NW) [25, 21, 22, 22, 15] 1485 = true := by quickRfl

/-- class `3c` -/
theorem fixK_3c : fixOK (planeL CFSG.KD.Fi24Net.NW) [11, 22, 4, 4, 23, 10] 378 = true := by quickRfl

/-- class `3d` -/
theorem fixK_3d : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 17, 22, 4, 5] 162 = true := by quickRfl

/-- class `4a` -/
theorem fixK_4a : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 8, 11, 5, 13, 18, 8, 11, 5, 13] 120 = true := by quickRfl

/-- class `4b` -/
theorem fixK_4b : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 14, 11, 24, 23, 20, 14, 11, 24, 23, 20, 14, 11, 24, 23] 64 = true := by quickRfl

/-- class `4c` -/
theorem fixK_4c : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 24, 8, 18, 7, 9, 23, 9, 24, 8, 18, 7, 9, 23] 8 = true := by quickRfl

/-- class `5a` -/
theorem fixK_5a : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 17, 14, 9, 17, 8, 14] 36 = true := by quickRfl

/-- class `6a` -/
theorem fixK_6a : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 14, 11, 24, 23, 20, 14, 11, 24, 23] 128 = true := by quickRfl

/-- class `6b` -/
theorem fixK_6b : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 6, 7, 12, 17, 14] 126 = true := by quickRfl

/-- class `6c` -/
theorem fixK_6c : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 17, 22, 6, 12, 8, 9, 10, 17, 22, 6, 12, 8, 9] 29 = true := by quickRfl

/-- class `6d` -/
theorem fixK_6d : fixOK (planeL CFSG.KD.Fi24Net.NW) [19, 24, 8, 12, 25] 72 = true := by quickRfl

/-- class `6e` -/
theorem fixK_6e : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 23, 22, 11, 12, 23] 45 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
