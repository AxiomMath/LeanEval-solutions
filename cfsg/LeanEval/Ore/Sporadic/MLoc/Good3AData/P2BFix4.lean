module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Good3A P2B fixed-point certificates, part 4
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

theorem p2b_13 : P2BAt 13 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 13)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 13 / 2 = 3 by decide]
  exact fix_pow 13 3 h

theorem p2b_20 : P2BAt 20 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 20)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 20 / 2 = 3 by decide]
  exact fix_pow 20 3 h

theorem p2b_26 : P2BAt 26 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 4 (word 26)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 26 / 2 = 4 by decide]
  exact fix_pow 26 4 h

theorem p2b_38 : P2BAt 38 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 38)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 38 / 2 = 6 by decide]
  exact fix_pow 38 6 h

theorem p2b_44 : P2BAt 44 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 44)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 44 / 2 = 6 by decide]
  exact fix_pow 44 6 h

theorem p2b_49 : P2BAt 49 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 49)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 49 / 2 = 6 by decide]
  exact fix_pow 49 6 h

theorem p2b_60 : P2BAt 60 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 9 (word 60)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 60 / 2 = 9 by decide]
  exact fix_pow 60 9 h

theorem p2b_67 : P2BAt 67 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 10 (word 67)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 67 / 2 = 10 by decide]
  exact fix_pow 67 10 h

theorem p2b_78 : P2BAt 78 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 78)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 78 / 2 = 12 by decide]
  exact fix_pow 78 12 h

theorem p2b_90 : P2BAt 90 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 15 (word 90)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 90 / 2 = 15 by decide]
  exact fix_pow 90 15 h

theorem p2b_103 : P2BAt 103 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 21 (word 103)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 103 / 2 = 21 by decide]
  exact fix_pow 103 21 h

end CFSG.LeanEval.Ore.M.Good3AData
