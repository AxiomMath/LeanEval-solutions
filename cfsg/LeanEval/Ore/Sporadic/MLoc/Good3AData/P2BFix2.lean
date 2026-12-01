module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Good3A P2B fixed-point certificates, part 2
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

theorem p2b_8 : P2BAt 8 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 2 (word 8)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 8 / 2 = 2 by decide]
  exact fix_pow 8 2 h

theorem p2b_16 : P2BAt 16 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 16)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 16 / 2 = 3 by decide]
  exact fix_pow 16 3 h

theorem p2b_22 : P2BAt 22 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 22)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 22 / 2 = 3 by decide]
  exact fix_pow 22 3 h

theorem p2b_35 : P2BAt 35 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 5 (word 35)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 35 / 2 = 5 by decide]
  exact fix_pow 35 5 h

theorem p2b_41 : P2BAt 41 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 41)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 41 / 2 = 6 by decide]
  exact fix_pow 41 6 h

theorem p2b_46 : P2BAt 46 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 46)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 46 / 2 = 6 by decide]
  exact fix_pow 46 6 h

theorem p2b_56 : P2BAt 56 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 8 (word 56)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 56 / 2 = 8 by decide]
  exact fix_pow 56 8 h

theorem p2b_64 : P2BAt 64 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 9 (word 64)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 64 / 2 = 9 by decide]
  exact fix_pow 64 9 h

theorem p2b_76 : P2BAt 76 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 76)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 76 / 2 = 12 by decide]
  exact fix_pow 76 12 h

theorem p2b_80 : P2BAt 80 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 80)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 80 / 2 = 12 by decide]
  exact fix_pow 80 12 h

theorem p2b_95 : P2BAt 95 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 18 (word 95)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 95 / 2 = 18 by decide]
  exact fix_pow 95 18 h

end CFSG.LeanEval.Ore.M.Good3AData
