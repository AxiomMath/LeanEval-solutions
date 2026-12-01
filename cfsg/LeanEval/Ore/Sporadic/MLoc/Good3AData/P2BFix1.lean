module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Good3A P2B fixed-point certificates, part 1
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

theorem p2b_2 : P2BAt 2 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 1 (word 2)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 2 / 2 = 1 by decide]
  exact fix_pow 2 1 h

theorem p2b_15 : P2BAt 15 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 15)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 15 / 2 = 3 by decide]
  exact fix_pow 15 3 h

theorem p2b_21 : P2BAt 21 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 21)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 21 / 2 = 3 by decide]
  exact fix_pow 21 3 h

theorem p2b_27 : P2BAt 27 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 4 (word 27)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 27 / 2 = 4 by decide]
  exact fix_pow 27 4 h

theorem p2b_39 : P2BAt 39 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 39)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 39 / 2 = 6 by decide]
  exact fix_pow 39 6 h

theorem p2b_45 : P2BAt 45 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 45)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 45 / 2 = 6 by decide]
  exact fix_pow 45 6 h

theorem p2b_52 : P2BAt 52 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 7 (word 52)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 52 / 2 = 7 by decide]
  exact fix_pow 52 7 h

theorem p2b_62 : P2BAt 62 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 9 (word 62)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 62 / 2 = 9 by decide]
  exact fix_pow 62 9 h

theorem p2b_75 : P2BAt 75 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 75)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 75 / 2 = 12 by decide]
  exact fix_pow 75 12 h

theorem p2b_79 : P2BAt 79 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 79)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 79 / 2 = 12 by decide]
  exact fix_pow 79 12 h

theorem p2b_94 : P2BAt 94 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 18 (word 94)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 94 / 2 = 18 by decide]
  exact fix_pow 94 18 h

theorem p2b_104 : P2BAt 104 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 21 (word 104)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 104 / 2 = 21 by decide]
  exact fix_pow 104 21 h

end CFSG.LeanEval.Ore.M.Good3AData
