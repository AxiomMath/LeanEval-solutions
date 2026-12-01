module

public import LeanEval.Ore.Sporadic.HND.OrderChk0
public import LeanEval.Ore.Sporadic.HND.OrderChk1
public import LeanEval.Ore.Sporadic.HND.OrderChk2
public import LeanEval.Ore.Sporadic.HND.OrderChk3
public import LeanEval.Ore.Sporadic.HND.OrderChk4
public import LeanEval.Ore.Sporadic.HND.OrderChk5
public import LeanEval.Ore.Sporadic.HND.Reps
public import LeanEval.Ore.Sporadic.HND.Data

/-!
# HN: `hord` for the generated representatives
-/

public section

namespace CFSG.LeanEval.Ore.HND

open CFSG.LeanEval.Ore.HNCls

/-- the representative of class `i` -/
@[expose] def rwTab (i : Fin 54) : List ℕ := rep (baseTab i) (kTab i)

theorem ord_rw (i : Fin 54) (hi : tbd i = false) : orderOf (wordPH (rwTab i)) = ordTab i := by
  have hk : ∀ i : Fin 54, Nat.Coprime (ordTab i) (kTab i) := by decide
  have hb : orderOf (wordPH (baseTab i)) = ordTab i := by
    fin_cases i
    · exact ordBase_0
    · exact ordBase_1
    · exact ordBase_2
    · exact ordBase_3
    · exact ordBase_4
    · exact ordBase_5
    · exact ordBase_6
    · exact ordBase_7
    · exact ordBase_8
    · exact ordBase_9
    · exact ordBase_10
    · exact ordBase_11
    · exact ordBase_12
    · exact ordBase_13
    · exact ordBase_14
    · exact ordBase_15
    · exact ordBase_16
    · exact ordBase_17
    · exact ordBase_18
    · exact ordBase_19
    · exact ordBase_20
    · exact ordBase_21
    · exact ordBase_22
    · exact ordBase_23
    · exact ordBase_24
    · exact ordBase_25
    · exact ordBase_26
    · exact ordBase_27
    · exact ordBase_28
    · exact ordBase_29
    · exact ordBase_30
    · exact ordBase_31
    · exact ordBase_32
    · exact ordBase_33
    · exact ordBase_34
    · exact ordBase_35
    · exact ordBase_36
    · exact ordBase_37
    · exact ordBase_38
    · exact ordBase_39
    · exact ordBase_40
    · exact ordBase_41
    · exact ordBase_42
    · exact ordBase_43
    · exact ordBase_44
    · exact ordBase_45
    · exact ordBase_46
    · exact ordBase_47
    · exact ordBase_48
    · exact ordBase_49
    · exact ordBase_50
    · exact ordBase_51
    · exact ordBase_52
    · exact ordBase_53
  rw [rwTab, ← wordPH_pow]
  rw [Nat.Coprime.orderOf_pow (by rw [hb]; exact hk i), hb]

end CFSG.LeanEval.Ore.HND
