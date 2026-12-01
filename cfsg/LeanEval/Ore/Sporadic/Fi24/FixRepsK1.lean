module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked Fix counts of the `K`-word class representatives (`FusionData`), chunk 1
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `6f` -/
theorem fixK_6f : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 17, 15, 19, 15, 12] 38 = true := by quickRfl

/-- class `6g` -/
theorem fixK_6g : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 9, 19, 14, 4, 21, 17, 4, 16, 6, 15] 2 = true := by quickRfl

/-- class `6h` -/
theorem fixK_6h : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 8, 9, 23, 15, 19] 18 = true := by quickRfl

/-- class `6i` -/
theorem fixK_6i : fixOK (planeL CFSG.KD.Fi24Net.NW) [6, 14, 7, 25, 24, 6] 18 = true := by quickRfl

/-- class `6j` -/
theorem fixK_6j : fixOK (planeL CFSG.KD.Fi24Net.NW) [14, 23, 18, 7, 12] 18 = true := by quickRfl

/-- class `7a` -/
theorem fixK_7a : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 10, 14, 9, 11] 21 = true := by quickRfl

/-- class `8a` -/
theorem fixK_8a : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 8, 11, 5, 13] 12 = true := by quickRfl

/-- class `8b` -/
theorem fixK_8b : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 24, 8, 18, 7, 9, 23] 4 = true := by quickRfl

/-- class `9a` -/
theorem fixK_9a : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 25, 20, 23, 14] 27 = true := by quickRfl

/-- class `9b` -/
theorem fixK_9b : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 19, 19, 15, 21] 45 = true := by quickRfl

/-- class `9c` -/
theorem fixK_9c : fixOK (planeL CFSG.KD.Fi24Net.NW) [8, 10, 12, 10, 24] 36 = true := by quickRfl

/-- class `9e` -/
theorem fixK_9e : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 20, 9, 9, 11, 18] 9 = true := by quickRfl

/-- class `9f` -/
theorem fixK_9f : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 4, 20, 11, 18, 19] 6 = true := by quickRfl

/-- class `10a` -/
theorem fixK_10a : fixOK (planeL CFSG.KD.Fi24Net.NW) [19, 11, 16, 17, 25] 12 = true := by quickRfl

/-- class `10b` -/
theorem fixK_10b : fixOK (planeL CFSG.KD.Fi24Net.NW) [6, 17, 7, 5, 10] 4 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
