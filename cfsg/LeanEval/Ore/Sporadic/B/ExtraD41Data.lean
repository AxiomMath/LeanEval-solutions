module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 41 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D41

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((121586, false), (34, false)), ((792241, false), (2, false)), ((420052, false), (32, false)), ((208697, false), (32, false)), ((276434, false), (32, false)), ((201856, false), (34, false)), ((372732, false), (34, false)), ((746812, false), (32, false)), ((390446, false), (2, false)), ((643583, false), (34, false)), ((844476, false), (34, false)), ((528396, false), (32, false)), ((547614, false), (32, false)), ((83502, false), (2, false)), ((746496, false), (32, false)), ((3247, false), (0, false)), ((580385, false), (34, false)), ((1042406, false), (0, false)), ((501685, false), (0, false)), ((373514, false), (2, false)), ((784550, false), (2, false)), ((735041, false), (2, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(286197, false), (667306, false), (1113478, false), (2099421, false)]
@[expose] def uL : List (ℕ × Bool) := [(35, false), (11, false), (8, false), (41, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (130853, false), (0, false), (257589, false), (0, false), (76353, false), (126784, false), (256, false), (120548, false), (40395, false), (112507, false), (174067, false), (145002, false), (95379, false), (154630, false), (196284, false), (196821, false), (46840, false), (164466, false), (200077, false), (244434, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [11, 13, 13, 4, 4, 7, 2, 14, 8, 1, 8, 4, 2, 4, 13, 13, 7, 8, 12, 4, 7, 11]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2257325, false), (121755, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3643371, false), (2557160, false))
@[expose] def bL (i : Fin 4) : Bool := (4 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D41
