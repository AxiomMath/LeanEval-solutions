module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 10 (order 8, class size 55085184000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C10

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((571267, false), (27, false)), ((66918, false), (18, false)), ((3089, false), (8, false)), ((623086, false), (27, false)), ((57827, false), (10, false)), ((654889, false), (18, false)), ((3620, false), (17, false)), ((631038, false), (24, false)), ((63285, false), (0, false)), ((16993, false), (25, false)), ((97565, false), (27, false)), ((93652, false), (10, false)), ((564777, false), (3, false)), ((625895, false), (3, false)), ((79139, false), (24, false)), ((71867, false), (26, false)), ((23295, false), (8, false)), ((558313, false), (26, false)), ((614916, false), (17, false)), ((537683, false), (25, false)), ((105247, false), (17, false)), ((590398, false), (24, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(18591, false), (241635, false), (362966, false), (531623, false), (1114789, false), (2111153, false)]
@[expose] def uL : List (ℕ × Bool) := [(515, false), (37, false), (35, false), (533, false), (547, false), (562, false)]
@[expose] def fN (i : Fin 6) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 6) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (46453, false), (0, false), (0, false), (108287, false), (78115, false), (99325, false), (0, false), (45525, false), (33116, false), (108154, false), (48671, false), (9395, false), (1130, false), (75035, false), (67552, false), (81395, false), (47051, false), (78691, false), (98715, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [63, 42, 44, 57, 15, 17, 9, 26, 26, 20, 63, 28, 15, 61, 53, 20, 6, 41, 29, 13, 37, 49]
@[expose] def aRed (j : Fin 22) (i : Fin 6) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((138957, false), (1492441, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2901925, false), (1777900, false))
@[expose] def bL (i : Fin 6) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C10
