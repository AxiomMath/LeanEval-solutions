module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Kernel-checked Fix counts of the `K`-word class representatives (`FusionData`), chunk 3
-/

public section

namespace CFSG.LeanEval.Ore.Fi24Fix

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `15c` -/
theorem fixK_15c : fixOK (planeL CFSG.KD.Fi24Net.NW) [8, 24, 18, 20, 21] 3 = true := by quickRfl

/-- class `16a` -/
theorem fixK_16a : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 14, 4, 18, 21] 2 = true := by quickRfl

/-- class `17a` -/
theorem fixK_17a : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 21, 4, 16, 25] 1 = true := by quickRfl

/-- class `18a` -/
theorem fixK_18a : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 23, 20, 8, 17] 12 = true := by quickRfl

/-- class `18b` -/
theorem fixK_18b : fixOK (planeL CFSG.KD.Fi24Net.NW) [24, 8, 10, 15, 19] 8 = true := by quickRfl

/-- class `18c` -/
theorem fixK_18c : fixOK (planeL CFSG.KD.Fi24Net.NW) [14, 25, 7, 20, 9] 3 = true := by quickRfl

/-- class `18d` -/
theorem fixK_18d : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 8, 22, 20, 7] 5 = true := by quickRfl

/-- class `18e` -/
theorem fixK_18e : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 9, 11, 11, 19] 3 = true := by quickRfl

/-- class `18f` -/
theorem fixK_18f : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 16, 5, 6, 21] 2 = true := by quickRfl

/-- class `20a` -/
theorem fixK_20a : fixOK (planeL CFSG.KD.Fi24Net.NW) [6, 19, 5, 20, 16] 4 = true := by quickRfl

/-- class `21a` -/
theorem fixK_21a : fixOK (planeL CFSG.KD.Fi24Net.NW) [9, 14, 11, 14, 12] 6 = true := by quickRfl

/-- class `22a` -/
theorem fixK_22a : fixOK (planeL CFSG.KD.Fi24Net.NW) [21, 4, 10, 10, 14] 3 = true := by quickRfl

/-- class `23a` -/
theorem fixK_23a : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 8, 19, 7, 16] 1 = true := by quickRfl

/-- class `23b` -/
theorem fixK_23b : fixOK (planeL CFSG.KD.Fi24Net.NW) [12, 8, 19, 7, 16] 1 = true := by quickRfl

/-- class `24a` -/
theorem fixK_24a : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 10, 22, 18, 9] 6 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24Fix
