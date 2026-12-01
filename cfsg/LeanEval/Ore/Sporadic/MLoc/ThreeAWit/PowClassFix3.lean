module

public import LeanEval.Ore.Sporadic.Fi24D.ClassId
import LeanEval.Ore.Sporadic.Fi24D.NonConjPow2
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Fixed-point certificates for the 3-parts of odd classes, part 3
-/

public section

namespace CFSG.LeanEval.Ore.M.PowFix

open CFSG.LeanEval.Ore.Fi24D CFSG.Sporadic.Fi24 CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.KC.Fi24FixP

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option Elab.async false

/-- fixed points of the 3-part of class `98` -/
theorem pf_98 : Nat.card {x : Fin 306936 // rep 98 ^ (ordT 98 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 98 / 3 := ⟨_, rfl⟩
  have hk' : k = 13 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 98)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 98 k h

/-- fixed points of the 3-part of class `99` -/
theorem pf_99 : Nat.card {x : Fin 306936 // rep 99 ^ (ordT 99 / 3) • x = x} = 3240 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 99 / 3 := ⟨_, rfl⟩
  have hk' : k = 13 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 99)).flatten 3240 = true := by
    subst hk'; quickRfl
  exact fix_pow 99 k h

/-- fixed points of the 3-part of class `100` -/
theorem pf_100 : Nat.card {x : Fin 306936 // rep 100 ^ (ordT 100 / 3) • x = x} = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ordT 100 / 3 := ⟨_, rfl⟩
  have hk' : k = 13 := by rw [hk]; decide
  rw [← hk]
  have h : fixOK (planeL CFSG.KD.Fi24Net.NW) (List.replicate k (word 100)).flatten 0 = true := by
    subst hk'; quickRfl
  exact fix_pow 100 k h

end CFSG.LeanEval.Ore.M.PowFix
