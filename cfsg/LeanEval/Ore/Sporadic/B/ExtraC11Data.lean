module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 11 (order 16, class size 1322044416000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C11

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((46708, false), (16, false)), ((50832, false), (7, false)), ((159319, false), (0, false)), ((114115, false), (2, false)), ((229065, false), (7, false)), ((151520, false), (21, false)), ((71496, false), (1, false)), ((147164, false), (20, false)), ((58226, false), (22, false)), ((237842, false), (1, false)), ((41644, false), (19, false)), ((19519, false), (19, false)), ((23118, false), (19, false)), ((57671, false), (1, false)), ((39212, false), (23, false)), ((204858, false), (7, false)), ((253182, false), (7, false)), ((126854, false), (6, false)), ((217618, false), (6, false)), ((250981, false), (6, false)), ((107354, false), (17, false)), ((47592, false), (3, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(834995, false), (3301110, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (8, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(127795, false), (333747, false), (0, false), (0, false), (1424489, false), (158039, false), (1281208, false), (326366, false), (1253496, false), (437103, false), (272595, false), (503557, false), (1559608, false), (1452024, false), (153375, false), (1492606, false), (1127628, false), (405640, false), (1471204, false), (496705, false), (293847, false), (358631, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 1, 2, 2, 1, 0, 3, 3, 3, 2, 3, 3, 2, 3, 0, 0, 2, 1, 2, 3, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2072104, false), (1365041, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2095153, false), (4102648, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C11
