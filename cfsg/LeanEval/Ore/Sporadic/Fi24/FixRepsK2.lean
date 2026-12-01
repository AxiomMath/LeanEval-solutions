module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked Fix counts of the `K`-word class representatives (`FusionData`), chunk 2
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `11a` -/
theorem fixK_11a : fixOK (planeL CFSG.KD.Fi24Net.NW) [5, 4, 12, 5, 12] 3 = true := by quickRfl

/-- class `12a` -/
theorem fixK_12a : fixOK (planeL CFSG.KD.Fi24Net.NW) [23, 15, 17, 16, 20] 36 = true := by quickRfl

/-- class `12b` -/
theorem fixK_12b : fixOK (planeL CFSG.KD.Fi24Net.NW) [13, 22, 19, 14, 23, 23] 21 = true := by quickRfl

/-- class `12c` -/
theorem fixK_12c : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 5, 5, 6, 24] 12 = true := by quickRfl

/-- class `12d` -/
theorem fixK_12d : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 14, 11, 24, 23] 16 = true := by quickRfl

/-- class `12e` -/
theorem fixK_12e : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 10, 16, 5, 25, 17, 17] 6 = true := by quickRfl

/-- class `12f` -/
theorem fixK_12f : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 21, 15, 25, 21] 18 = true := by quickRfl

/-- class `12g` -/
theorem fixK_12g : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 17, 22, 6, 12, 8, 9] 1 = true := by quickRfl

/-- class `12h` -/
theorem fixK_12h : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 7, 13, 23, 20] 5 = true := by quickRfl

/-- class `12k` -/
theorem fixK_12k : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 7, 13, 9, 15] 2 = true := by quickRfl

/-- class `12l` -/
theorem fixK_12l : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 19, 9, 11, 22] 4 = true := by quickRfl

/-- class `12m` -/
theorem fixK_12m : fixOK (planeL CFSG.KD.Fi24Net.NW) [20, 19, 20, 15, 7] 2 = true := by quickRfl

/-- class `13a` -/
theorem fixK_13a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 8, 25, 10, 19] 6 = true := by quickRfl

/-- class `14a` -/
theorem fixK_14a : fixOK (planeL CFSG.KD.Fi24Net.NW) [17, 22, 19, 20, 6] 5 = true := by quickRfl

/-- class `15a` -/
theorem fixK_15a : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 5, 20, 19, 24] 15 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
