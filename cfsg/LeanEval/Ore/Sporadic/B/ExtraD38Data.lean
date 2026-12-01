module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 38 (E1) (order 20, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D38

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((80987, false), (518, false)), ((2118668, false), (5, false)), ((2195203, false), (517, false)), ((30402, false), (516, false)), ((2099193, false), (517, false)), ((2143934, false), (516, false)), ((2128206, false), (0, false)), ((2209464, false), (5, false)), ((49292, false), (4, false)), ((82788, false), (5, false)), ((2209825, false), (514, false)), ((2155756, false), (515, false)), ((4027, false), (514, false)), ((8428, false), (518, false)), ((2216650, false), (6, false)), ((100910, false), (513, false)), ((2104543, false), (513, false)), ((2180020, false), (512, false)), ((99586, false), (517, false)), ((2111839, false), (6, false)), ((2127542, false), (5, false)), ((2153420, false), (519, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(214001, false), (3178264, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (1330590, false), (0, false), (1351810, false), (1384835, false), (1888027, false), (1404018, false), (1638834, false), (599925, false), (329032, false), (1318123, false), (1621133, false), (378780, false), (1630339, false), (10907, false), (64622, false), (649689, false), (874533, false), (1439818, false), (369450, false), (819699, false), (1665966, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 2, 1, 2, 3, 2, 2, 3, 3, 3, 0, 0, 1, 1, 3, 0, 0, 3, 3, 3, 1, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3889931, false), (3930170, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1362425, false), (519907, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D38
