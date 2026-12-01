module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 54 (E1) (order 14, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D54

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((2223725, false), (10, false)), ((2201275, false), (5, false)), ((2149708, false), (15, false)), ((2220570, false), (10, false)), ((81170, false), (5, false)), ((74707, false), (15, false)), ((2180529, false), (8, false)), ((817, false), (4, false)), ((73844, false), (0, false)), ((99003, false), (15, false)), ((2213378, false), (7, false)), ((2196700, false), (4, false)), ((2211014, false), (8, false)), ((2155057, false), (8, false)), ((2125980, false), (10, false)), ((90249, false), (10, false)), ((2139821, false), (4, false)), ((34415, false), (7, false)), ((2179273, false), (1, false)), ((41335, false), (3, false)), ((97968, false), (0, false)), ((2175884, false), (7, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(143714, false), (2421158, false)]
@[expose] def uL : List (ℕ × Bool) := [(1, false), (2, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (1845943, false), (574041, false), (327244, false), (1645425, false), (355730, false), (1148083, false), (1934231, false), (1175591, false), (1174035, false), (835635, false), (1092077, false), (129130, false), (788084, false), (1573839, false), (1678474, false), (1054787, false), (1124942, false), (801817, false), (1147170, false), (837683, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [1, 2, 2, 2, 0, 2, 0, 0, 1, 3, 2, 0, 3, 2, 2, 3, 1, 0, 3, 0, 2, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1923125, false), (29155, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((147402, false), (3638865, false))
@[expose] def bL (i : Fin 2) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D54
