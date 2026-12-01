module

public import LeanEval.Ore.Sporadic.Fi24D.ClassId
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fixed-point certificates for the 3-parts of odd classes, part 4
-/

public section

namespace CFSG.LeanEval.Ore.M.PowFix

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- fixed points of the 3-part of class `101` -/
theorem pf_101 : Nat.card {x : Fin 306936 // rep 101 ^ (ordT 101 / 3) • x = x} = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 101 / 3 := ⟨_, rfl⟩
  have hk' : k = 13 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 101)).flatten 0 = true := by
    subst hk'; quickRfl
  exact fix_pow 101 k h

/-- fixed points of the 3-part of class `105` -/
theorem pf_105 : Nat.card {x : Fin 306936 // rep 105 ^ (ordT 105 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 105 / 3 := ⟨_, rfl⟩
  have hk' : k = 15 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 105)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 105 k h

/-- fixed points of the 3-part of class `106` -/
theorem pf_106 : Nat.card {x : Fin 306936 // rep 106 ^ (ordT 106 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 106 / 3 := ⟨_, rfl⟩
  have hk' : k = 15 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 106)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 106 k h

end CFSG.LeanEval.Ore.M.PowFix
