module

public import LeanEval.Ore.Sporadic.Fi24D.ClassId
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fixed-point certificates for the 3-parts of odd classes, part 1
-/

public section

namespace CFSG.LeanEval.Ore.M.PowFix

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- fixed points of the 3-part of class `31` -/
theorem pf_31 : Nat.card {x : Fin 306936 // rep 31 ^ (ordT 31 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 31 / 3 := ⟨_, rfl⟩
  have hk' : k = 3 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 31)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 31 k h

/-- fixed points of the 3-part of class `54` -/
theorem pf_54 : Nat.card {x : Fin 306936 // rep 54 ^ (ordT 54 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 54 / 3 := ⟨_, rfl⟩
  have hk' : k = 5 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 54)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 54 k h

/-- fixed points of the 3-part of class `69` -/
theorem pf_69 : Nat.card {x : Fin 306936 // rep 69 ^ (ordT 69 / 3) • x = x} = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 69 / 3 := ⟨_, rfl⟩
  have hk' : k = 7 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 69)).flatten 0 = true := by
    subst hk'; quickRfl
  exact fix_pow 69 k h

/-- fixed points of the 3-part of class `83` -/
theorem pf_83 : Nat.card {x : Fin 306936 // rep 83 ^ (ordT 83 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 83 / 3 := ⟨_, rfl⟩
  have hk' : k = 9 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 83)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 83 k h

end CFSG.LeanEval.Ore.M.PowFix
