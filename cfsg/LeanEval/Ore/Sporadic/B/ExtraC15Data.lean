module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 15 (order 8, class size 82627776000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C15

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((250631, false), (8, false)), ((892503, false), (9, false)), ((499461, false), (9, false)), ((892535, false), (9, false)), ((749263, false), (8, false)), ((668283, false), (1, false)), ((234714, false), (9, false)), ((256736, false), (1, false)), ((199969, false), (9, false)), ((639823, false), (0, false)), ((969273, false), (1, false)), ((969618, false), (1, false)), ((476953, false), (8, false)), ((223009, false), (0, false)), ((171577, false), (0, false)), ((296653, false), (8, false)), ((821916, false), (1, false)), ((969948, false), (0, false)), ((831169, false), (8, false)), ((552662, false), (9, false)), ((947946, false), (9, false)), ((276792, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(181938, false), (529787, false), (1086201, false), (2426143, false)]
@[expose] def uL : List (ℕ × Bool) := [(8, false), (4, false), (14, false), (11, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (8, false), (2, false), (390225, false), (376322, false), (281317, false), (18395, false), (363724, false), (383196, false), (288448, false), (279372, false), (262988, false), (115796, false), (60369, false), (103306, false), (30396, false), (270590, false), (340721, false), (288334, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [14, 7, 2, 1, 1, 8, 3, 10, 7, 15, 5, 15, 14, 11, 11, 9, 4, 12, 11, 14, 7, 6]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3492759, false), (1472551, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2505218, false), (746644, false))
@[expose] def bL (i : Fin 4) : Bool := (5 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C15
