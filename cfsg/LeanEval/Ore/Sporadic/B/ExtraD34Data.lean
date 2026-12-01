module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 34 (E1) (order 6, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D34

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((740975, false), (17, false)), ((1137, false), (5, false)), ((675483, false), (6, false)), ((675175, false), (6, false)), ((212112, false), (16, false)), ((610675, false), (4, false)), ((680991, false), (7, false)), ((720965, false), (21, false)), ((66935, false), (17, false)), ((163085, false), (5, false)), ((4632, false), (23, false)), ((745090, false), (22, false)), ((73151, false), (22, false)), ((618544, false), (22, false)), ((751554, false), (16, false)), ((13553, false), (21, false)), ((80264, false), (5, false)), ((534806, false), (7, false)), ((527663, false), (7, false)), ((96518, false), (0, false)), ((92426, false), (16, false)), ((730857, false), (5, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(448836, false), (681628, false), (1292753, false), (2099343, false)]
@[expose] def uL : List (ℕ × Bool) := [(128, false), (2, false), (131, false), (8, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (220217, false), (0, false), (155018, false), (93874, false), (146946, false), (0, false), (200171, false), (204589, false), (198388, false), (211562, false), (8669, false), (242005, false), (51364, false), (160198, false), (247392, false), (238227, false), (222918, false), (140556, false), (248041, false), (255099, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [7, 2, 7, 8, 8, 7, 7, 1, 14, 5, 1, 11, 8, 15, 7, 6, 3, 5, 1, 3, 9, 3]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2150971, false), (3185735, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((901103, false), (3561244, false))
@[expose] def bL (i : Fin 4) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D34
