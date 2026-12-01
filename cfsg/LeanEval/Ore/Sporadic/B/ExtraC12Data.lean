module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 12 (order 8, class size 165255552000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C12

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1391956, false), (6, false)), ((518669, false), (6, false)), ((1200600, false), (6, false)), ((39743, false), (6, false)), ((461165, false), (0, false)), ((65518, false), (4, false)), ((1066149, false), (4, false)), ((334402, false), (4, false)), ((652, false), (4, false)), ((217783, false), (4, false)), ((293774, false), (4, false)), ((241016, false), (4, false)), ((494215, false), (2, false)), ((1089209, false), (2, false)), ((249847, false), (2, false)), ((1289212, false), (0, false)), ((1185448, false), (0, false)), ((169833, false), (6, false)), ((1297256, false), (0, false)), ((108897, false), (4, false)), ((1464069, false), (6, false)), ((1236507, false), (2, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(4483, false), (8417, false), (462279, false), (773753, false), (1099030, false), (2312036, false)]
@[expose] def uL : List (ℕ × Bool) := [(19, false), (22, false), (261, false), (268, false), (285, false), (271, false)]
@[expose] def fN (i : Fin 6) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 6) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (3395, false), (249371, false), (66661, false), (0, false), (182286, false), (181732, false), (133151, false), (117462, false), (18019, false), (35904, false), (33432, false), (67204, false), (164275, false), (149171, false), (115885, false), (247717, false), (249386, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [49, 25, 50, 61, 41, 14, 2, 42, 7, 47, 52, 41, 63, 58, 1, 10, 30, 52, 56, 45, 23, 30]
@[expose] def aRed (j : Fin 22) (i : Fin 6) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2728178, false), (401962, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((4044283, false), (1678145, false))
@[expose] def bL (i : Fin 6) : Bool := (63 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C12
