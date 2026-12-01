module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5AW5_1.Wit
public import LeanEval.Ore.Sporadic.B.P5AW5_2.Wit
public import LeanEval.Ore.Sporadic.B.P5AW5_3.Wit
public import LeanEval.Ore.Sporadic.B.P5AW5_4.Wit
public import LeanEval.Ore.Sporadic.B.P5AW5_5.Wit
public import LeanEval.Ore.Sporadic.B.P5AW5_6.Wit
public import LeanEval.Ore.Sporadic.B.P5AW5_7.Wit

/-!
# P5A outer base witnesses for `Rk 5` (order 8)

`sFiveA * (Rk 5)^n`, `1 ≤ n < 8`, is a commutator in `B` (sorried; to be certified in the
`B/Slp31`, `B/Slp17` layout using `tools/bm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `sFiveA * (Rk 5)^1` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_1` (invpair witness). -/
theorem outer_wit_5_1 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 1 :=
  CFSG.LeanEval.Ore.P5AW5_1.wit

/-- `sFiveA * (Rk 5)^2` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_2` (invpair witness). -/
theorem outer_wit_5_2 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 2 :=
  CFSG.LeanEval.Ore.P5AW5_2.wit

/-- `sFiveA * (Rk 5)^3` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_3` (invpair witness). -/
theorem outer_wit_5_3 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 3 :=
  CFSG.LeanEval.Ore.P5AW5_3.wit

/-- `sFiveA * (Rk 5)^4` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_4` (invpair witness). -/
theorem outer_wit_5_4 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 4 :=
  CFSG.LeanEval.Ore.P5AW5_4.wit

/-- `sFiveA * (Rk 5)^5` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_5` (invpair witness). -/
theorem outer_wit_5_5 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 5 :=
  CFSG.LeanEval.Ore.P5AW5_5.wit

/-- `sFiveA * (Rk 5)^6` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_6` (invpair witness). -/
theorem outer_wit_5_6 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 6 :=
  CFSG.LeanEval.Ore.P5AW5_6.wit

/-- `sFiveA * (Rk 5)^7` (`Rk 5` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW5_7` (invpair witness). -/
theorem outer_wit_5_7 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 5 ^ 7 :=
  CFSG.LeanEval.Ore.P5AW5_7.wit

end CFSG.LeanEval.Ore.P5A
