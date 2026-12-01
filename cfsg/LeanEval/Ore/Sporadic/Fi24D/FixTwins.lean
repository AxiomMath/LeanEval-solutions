module

public import Certificates.Kernel.Sporadic.Fi24Base.Check
public import Certificates.Kernel.Sporadic.Fi24Net.Letters
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fix counts of the replacement representatives (twin classes `12j, 23b, 24d, 27c, 36b, 39b`)
-/

public section

namespace CFSG.LeanEval.Ore.Fi24D

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

set_option Elab.async false

/-- class `12j`: replacement representative (a random short word, GAP-certified to lie in a class different from its siblings') -/
theorem fixD_12j : fixOK (planeL CFSG.KD.Fi24Net.NW) [18, 21, 25, 11, 16, 17, 6, 13, 2, 18, 8, 18] 0 = true := by quickRfl

/-- class `23b`: replacement representative (a random short word, GAP-certified to lie in a class different from its siblings') -/
theorem fixD_23b : fixOK (planeL CFSG.KD.Fi24Net.NW) [22, 7, 0, 5, 7] 1 = true := by quickRfl

/-- class `24d`: replacement representative (a random short word, GAP-certified to lie in a class different from its siblings') -/
theorem fixD_24d : fixOK (planeL CFSG.KD.Fi24Net.NW) [1, 9, 24, 21] 0 = true := by quickRfl

/-- class `27c`: replacement representative (a random short word, GAP-certified to lie in a class different from its siblings') -/
theorem fixD_27c : fixOK (planeL CFSG.KD.Fi24Net.NW) [8, 13, 16, 1, 15, 0, 14] 0 = true := by quickRfl

/-- class `36b`: replacement representative (a random short word, GAP-certified to lie in a class different from its siblings') -/
theorem fixD_36b : fixOK (planeL CFSG.KD.Fi24Net.NW) [2, 18, 17, 22, 12, 18, 8, 24, 0] 0 = true := by quickRfl

/-- class `39b`: replacement representative (a random short word, GAP-certified to lie in a class different from its siblings') -/
theorem fixD_39b : fixOK (planeL CFSG.KD.Fi24Net.NW) [15, 11, 22, 10, 20] 3 = true := by quickRfl

end CFSG.LeanEval.Ore.Fi24D
