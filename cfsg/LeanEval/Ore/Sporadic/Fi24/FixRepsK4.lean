module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked Fix counts of the `K`-word class representatives (`FusionData`), chunk 4
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `24b` -/
theorem fixK_24b : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 14, 15, 8, 7] 6 = true := by quickRfl

/-- class `24e` -/
theorem fixK_24e : fixOK (planeL CFSG.KD.Fi24Net.NW) [23, 20, 7, 9, 11] 1 = true := by quickRfl

/-- class `26a` -/
theorem fixK_26a : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 5, 5, 23, 4] 2 = true := by quickRfl

/-- class `27a` -/
theorem fixK_27a : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 6, 23, 11, 25] 3 = true := by quickRfl

/-- class `28a` -/
theorem fixK_28a : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 7, 25, 18, 13] 1 = true := by quickRfl

/-- class `30a` -/
theorem fixK_30a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 20, 13, 4, 16] 3 = true := by quickRfl

/-- class `30b` -/
theorem fixK_30b : fixOK (planeL CFSG.KD.Fi24Net.NW) [16, 14, 7, 18, 22] 1 = true := by quickRfl

/-- class `35a` -/
theorem fixK_35a : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 22, 8, 20, 20] 1 = true := by quickRfl

/-- class `36c` -/
theorem fixK_36c : fixOK (planeL CFSG.KD.Fi24Net.NW) [10, 16, 25, 20, 8] 3 = true := by quickRfl

/-- class `36d` -/
theorem fixK_36d : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 19, 5, 20, 13] 1 = true := by quickRfl

/-- class `39a` -/
theorem fixK_39a : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 21, 17, 21, 10] 3 = true := by quickRfl

/-- class `39b` -/
theorem fixK_39b : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 21, 17, 21, 10] 3 = true := by quickRfl

/-- class `42a` -/
theorem fixK_42a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 4, 21, 13, 25] 2 = true := by quickRfl

/-- class `60a` -/
theorem fixK_60a : fixOK (planeL CFSG.KD.Fi24Net.NW) [7, 25, 14, 23, 23] 1 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
