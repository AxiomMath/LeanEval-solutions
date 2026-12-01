module

public import LeanEval.Ore.Sporadic.Fi24D.ClassId
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fixed-point certificates for the 3-parts of odd classes, part 2
-/

public section

namespace CFSG.LeanEval.Ore.M.PowFix

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- fixed points of the 3-part of class `84` -/
theorem pf_84 : Nat.card {x : Fin 306936 // rep 84 ^ (ordT 84 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 84 / 3 := ⟨_, rfl⟩
  have hk' : k = 9 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 84)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 84 k h

/-- fixed points of the 3-part of class `85` -/
theorem pf_85 : Nat.card {x : Fin 306936 // rep 85 ^ (ordT 85 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 85 / 3 := ⟨_, rfl⟩
  have hk' : k = 9 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 85)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 85 k h

/-- fixed points of the 3-part of class `91` -/
theorem pf_91 : Nat.card {x : Fin 306936 // rep 91 ^ (ordT 91 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 91 / 3 := ⟨_, rfl⟩
  have hk' : k = 11 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 91)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 91 k h

/-- fixed points of the 3-part of class `92` -/
theorem pf_92 : Nat.card {x : Fin 306936 // rep 92 ^ (ordT 92 / 3) • x = x} = 1485 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 92 / 3 := ⟨_, rfl⟩
  have hk' : k = 11 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 92)).flatten 1485 = true := by
    subst hk'; quickRfl
  exact fix_pow 92 k h

end CFSG.LeanEval.Ore.M.PowFix
