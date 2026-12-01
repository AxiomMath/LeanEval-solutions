module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 43 (E1) (order 10, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D43

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((191186, false), (4, false)), ((252304, false), (38, false)), ((101633, false), (36, false)), ((102319, false), (2, false)), ((104612, false), (4, false)), ((62477, false), (35, false)), ((217808, false), (4, false)), ((97479, false), (36, false)), ((93619, false), (4, false)), ((153296, false), (5, false)), ((156624, false), (5, false)), ((31532, false), (4, false)), ((254738, false), (1, false)), ((241903, false), (4, false)), ((254868, false), (4, false)), ((25323, false), (34, false)), ((34270, false), (6, false)), ((245461, false), (33, false)), ((72532, false), (36, false)), ((215778, false), (37, false)), ((21083, false), (6, false)), ((66090, false), (32, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(343146, false), (723524, false), (1165085, false), (2169219, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (65, false), (6, false), (64, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (122436, false), (248214, false), (16375, false), (0, false), (207166, false), (257097, false), (256631, false), (160336, false), (212534, false), (105363, false), (221755, false), (141939, false), (70748, false), (458, false), (133067, false), (79364, false), (26376, false), (79802, false), (97434, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [10, 5, 1, 0, 14, 5, 8, 10, 1, 9, 14, 4, 10, 4, 5, 15, 5, 2, 1, 3, 4, 10]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2295474, false), (3865505, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((4111032, false), (1160660, false))
@[expose] def bL (i : Fin 4) : Bool := (6 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D43
