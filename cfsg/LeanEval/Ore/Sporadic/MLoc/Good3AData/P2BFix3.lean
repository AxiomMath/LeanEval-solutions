module

public import LeanEval.Ore.Sporadic.MLoc.Good3AData.Defs
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Good3A P2B fixed-point certificates, part 3
-/

public section

namespace CFSG.LeanEval.Ore.M.Good3AData

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

theorem p2b_10 : P2BAt 10 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 2 (word 10)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 10 / 2 = 2 by decide]
  exact fix_pow 10 2 h

theorem p2b_19 : P2BAt 19 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 3 (word 19)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 19 / 2 = 3 by decide]
  exact fix_pow 19 3 h

theorem p2b_25 : P2BAt 25 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 4 (word 25)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 25 / 2 = 4 by decide]
  exact fix_pow 25 4 h

theorem p2b_37 : P2BAt 37 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 37)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 37 / 2 = 6 by decide]
  exact fix_pow 37 6 h

theorem p2b_42 : P2BAt 42 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 42)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 42 / 2 = 6 by decide]
  exact fix_pow 42 6 h

theorem p2b_47 : P2BAt 47 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 6 (word 47)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 47 / 2 = 6 by decide]
  exact fix_pow 47 6 h

theorem p2b_58 : P2BAt 58 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 9 (word 58)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 58 / 2 = 9 by decide]
  exact fix_pow 58 9 h

theorem p2b_65 : P2BAt 65 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 9 (word 65)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 65 / 2 = 9 by decide]
  exact fix_pow 65 9 h

theorem p2b_77 : P2BAt 77 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 77)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 77 / 2 = 12 by decide]
  exact fix_pow 77 12 h

theorem p2b_81 : P2BAt 81 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 12 (word 81)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 81 / 2 = 12 by decide]
  exact fix_pow 81 12 h

theorem p2b_96 : P2BAt 96 := by
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate 18 (word 96)).flatten 504 = true := by quickRfl
  unfold P2BAt
  rw [show ordT 96 / 2 = 18 by decide]
  exact fix_pow 96 18 h

end CFSG.LeanEval.Ore.M.Good3AData
