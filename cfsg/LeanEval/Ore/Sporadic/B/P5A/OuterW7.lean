module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5AW7_1.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_3.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_5.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_9.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_11.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_13.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_12.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_10.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_7.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_8.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_6.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_4.Wit
public import LeanEval.Ore.Sporadic.B.P5AW7_2.Wit

/-!
# P5A outer base witnesses for `Rk 7` (order 14)

`sFiveA * (Rk 7)^n`, `1 ≤ n < 14`, is a commutator in `B` (sorried; to be certified in the
`B/Slp31`, `B/Slp17` layout using `tools/bm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `sFiveA * (Rk 7)^1` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_1` (witness `x = n·h`, `h` an involution inverting `r`). -/
theorem outer_wit_7_1 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 1 :=
  CFSG.LeanEval.Ore.P5AW7_1.wit

/-- `sFiveA * (Rk 7)^2` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_2` (invpair witness). -/
theorem outer_wit_7_2 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 2 :=
  CFSG.LeanEval.Ore.P5AW7_2.wit

/-- `sFiveA * (Rk 7)^3` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_3` (witness `x = n·h`, `h` an involution inverting `r`). -/
theorem outer_wit_7_3 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 3 :=
  CFSG.LeanEval.Ore.P5AW7_3.wit

/-- `sFiveA * (Rk 7)^4` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_4` (invpair witness). -/
theorem outer_wit_7_4 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 4 :=
  CFSG.LeanEval.Ore.P5AW7_4.wit

/-- `sFiveA * (Rk 7)^5` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_5` (witness `x = n·h`, `h` an involution inverting `r`). -/
theorem outer_wit_7_5 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 5 :=
  CFSG.LeanEval.Ore.P5AW7_5.wit

/-- `sFiveA * (Rk 7)^6` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_6` (invpair witness). -/
theorem outer_wit_7_6 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 6 :=
  CFSG.LeanEval.Ore.P5AW7_6.wit

/-- `sFiveA * (Rk 7)^7` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_7` (invpair witness). -/
theorem outer_wit_7_7 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 7 :=
  CFSG.LeanEval.Ore.P5AW7_7.wit

/-- `sFiveA * (Rk 7)^8` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_8` (invpair witness). -/
theorem outer_wit_7_8 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 8 :=
  CFSG.LeanEval.Ore.P5AW7_8.wit

/-- `sFiveA * (Rk 7)^9` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_9` (witness `x = n·h`, `h` an involution inverting `r`). -/
theorem outer_wit_7_9 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 9 :=
  CFSG.LeanEval.Ore.P5AW7_9.wit

/-- `sFiveA * (Rk 7)^10` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_10` (invpair witness). -/
theorem outer_wit_7_10 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 10 :=
  CFSG.LeanEval.Ore.P5AW7_10.wit

/-- `sFiveA * (Rk 7)^11` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_11` (witness `x = n·h`, `h` an involution inverting `r`). -/
theorem outer_wit_7_11 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 11 :=
  CFSG.LeanEval.Ore.P5AW7_11.wit

/-- `sFiveA * (Rk 7)^12` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_12` (invpair witness). -/
theorem outer_wit_7_12 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 12 :=
  CFSG.LeanEval.Ore.P5AW7_12.wit

/-- `sFiveA * (Rk 7)^13` (`Rk 7` has order 14 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW7_13` (witness `x = n·h`, `h` an involution inverting `r`). -/
theorem outer_wit_7_13 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 7 ^ 13 :=
  CFSG.LeanEval.Ore.P5AW7_13.wit

end CFSG.LeanEval.Ore.P5A
