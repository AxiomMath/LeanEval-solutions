module

public import LeanEval.Ore.Sporadic.B.P5A.OuterBase
public import LeanEval.Ore.Sporadic.B.P5AW6_1.Wit
public import LeanEval.Ore.Sporadic.B.P5AW6_2.Wit
public import LeanEval.Ore.Sporadic.B.P5AW6_3.Wit
public import LeanEval.Ore.Sporadic.B.P5AW6_4.Wit
public import LeanEval.Ore.Sporadic.B.P5AW6_5.Wit
public import LeanEval.Ore.Sporadic.B.P5AW6_6.Wit
public import LeanEval.Ore.Sporadic.B.P5AW6_7.Wit

/-!
# P5A outer base witnesses for `Rk 6` (order 8)

`sFiveA * (Rk 6)^n`, `1 ≤ n < 8`, is a commutator in `B` (sorried; to be certified in the
`B/Slp31`, `B/Slp17` layout using `tools/bm`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `sFiveA * (Rk 6)^1` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_1` (invpair witness). -/
theorem outer_wit_6_1 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 1 :=
  CFSG.LeanEval.Ore.P5AW6_1.wit

/-- `sFiveA * (Rk 6)^2` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_2` (invpair witness). -/
theorem outer_wit_6_2 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 2 :=
  CFSG.LeanEval.Ore.P5AW6_2.wit

/-- `sFiveA * (Rk 6)^3` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_3` (invpair witness). -/
theorem outer_wit_6_3 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 3 :=
  CFSG.LeanEval.Ore.P5AW6_3.wit

/-- `sFiveA * (Rk 6)^4` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_4` (invpair witness). -/
theorem outer_wit_6_4 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 4 :=
  CFSG.LeanEval.Ore.P5AW6_4.wit

/-- `sFiveA * (Rk 6)^5` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_5` (invpair witness). -/
theorem outer_wit_6_5 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 5 :=
  CFSG.LeanEval.Ore.P5AW6_5.wit

/-- `sFiveA * (Rk 6)^6` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_6` (invpair witness). -/
theorem outer_wit_6_6 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 6 :=
  CFSG.LeanEval.Ore.P5AW6_6.wit

/-- `sFiveA * (Rk 6)^7` (`Rk 6` has order 8 in `C_B(sFiveA)/⟨sFiveA⟩ ≅ HS:2`) is a commutator.
Certified by `P5AW6_7` (invpair witness). -/
theorem outer_wit_6_7 : ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk 6 ^ 7 :=
  CFSG.LeanEval.Ore.P5AW6_7.wit

end CFSG.LeanEval.Ore.P5A
