module

public import LeanEval.Ore.Sporadic.Co2.OrdersDef
public import LeanEval.Ore.Sporadic.Co2.OrdersP0
public import LeanEval.Ore.Sporadic.Co2.OrdersP1
public import LeanEval.Ore.Sporadic.Co2.OrdersP2
public import LeanEval.Ore.Sporadic.Co2.OrdersP3
public import LeanEval.Ore.Sporadic.Co2.OrdersP4
public import LeanEval.Ore.Sporadic.Co2.OrdersP5
public import LeanEval.Ore.Sporadic.Co2.OrdersP6
public import LeanEval.Ore.Sporadic.Co2.OrdersP7
public import LeanEval.Ore.Sporadic.Co2.OrdersP8
public import LeanEval.Ore.Sporadic.Co2.OrdersP9
public import LeanEval.Ore.Sporadic.Co2.OrdersP10
public import LeanEval.Ore.Sporadic.Co2.OrdersP11

/-! # Certificate chunk for Conway group Co₂

One slice of the kernel-checked certificate used in the Ore argument for Conway group Co₂ (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `ordersOK`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.Co2M

theorem ordersOK : ∀ i : Fin 60, 0 < co2RepOrder i ∧
    eqD DD (powL DD (evalWL DD (co2RepWord i)) (co2RepOrder i)) (idL DD) = true ∧
    ∀ p ∈ (co2RepOrder i).primeFactors,
      eqD DD (powL DD (evalWL DD (co2RepWord i)) (co2RepOrder i / p)) (idL DD) = false := by
  intro i
  fin_cases i
  exacts [ordersOK_0, ordersOK_1, ordersOK_2, ordersOK_3, ordersOK_4, ordersOK_5, ordersOK_6, ordersOK_7, ordersOK_8, ordersOK_9, ordersOK_10, ordersOK_11, ordersOK_12, ordersOK_13, ordersOK_14, ordersOK_15, ordersOK_16, ordersOK_17, ordersOK_18, ordersOK_19, ordersOK_20, ordersOK_21, ordersOK_22, ordersOK_23, ordersOK_24, ordersOK_25, ordersOK_26, ordersOK_27, ordersOK_28, ordersOK_29, ordersOK_30, ordersOK_31, ordersOK_32, ordersOK_33, ordersOK_34, ordersOK_35, ordersOK_36, ordersOK_37, ordersOK_38, ordersOK_39, ordersOK_40, ordersOK_41, ordersOK_42, ordersOK_43, ordersOK_44, ordersOK_45, ordersOK_46, ordersOK_47, ordersOK_48, ordersOK_49, ordersOK_50, ordersOK_51, ordersOK_52, ordersOK_53, ordersOK_54, ordersOK_55, ordersOK_56, ordersOK_57, ordersOK_58, ordersOK_59]

end CFSG.LeanEval.Ore.Co2M
