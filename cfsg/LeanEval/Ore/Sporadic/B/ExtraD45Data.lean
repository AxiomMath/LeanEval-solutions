module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 45 (E1) (order 30, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D45

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((910253, false), (4, false)), ((625159, false), (2, false)), ((73811, false), (65, false)), ((536202, false), (1, false)), ((385166, false), (66, false)), ((852956, false), (1, false)), ((18075, false), (65, false)), ((36747, false), (65, false)), ((524898, false), (7, false)), ((263908, false), (67, false)), ((100944, false), (0, false)), ((830924, false), (5, false)), ((17669, false), (7, false)), ((887833, false), (65, false)), ((600912, false), (7, false)), ((124801, false), (70, false)), ((631860, false), (7, false)), ((322804, false), (5, false)), ((102021, false), (67, false)), ((83057, false), (4, false)), ((362337, false), (69, false)), ((323274, false), (64, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1843744, false), (2484993, false)]
@[expose] def uL : List (ℕ × Bool) := [(2, false), (34, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(576961, false), (0, false), (169774, false), (512342, false), (388610, false), (0, false), (430084, false), (815864, false), (686045, false), (247843, false), (812334, false), (390308, false), (968008, false), (702811, false), (628651, false), (218084, false), (996252, false), (256796, false), (8611, false), (471677, false), (1044487, false), (467661, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 1, 1, 0, 1, 3, 3, 3, 3, 2, 2, 1, 2, 3, 0, 1, 3, 3, 0, 2, 2, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1343109, false), (2811562, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1770841, false), (2110805, false))
@[expose] def bL (i : Fin 2) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D45
