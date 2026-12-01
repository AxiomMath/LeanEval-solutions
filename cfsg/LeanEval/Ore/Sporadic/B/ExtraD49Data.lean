module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 49 (E1) (order 11, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D49

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((167103, false), (11, false)), ((2656, false), (3, false)), ((8244, false), (35, false)), ((160790, false), (41, false)), ((77223, false), (43, false)), ((171353, false), (3, false)), ((160143, false), (10, false)), ((87472, false), (9, false)), ((31817, false), (33, false)), ((186541, false), (11, false)), ((253155, false), (1, false)), ((95561, false), (1, false)), ((253852, false), (32, false)), ((151926, false), (43, false)), ((222227, false), (35, false)), ((44272, false), (9, false)), ((67548, false), (8, false)), ((111679, false), (33, false)), ((17720, false), (43, false)), ((252760, false), (1, false)), ((199598, false), (10, false)), ((211706, false), (41, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(276336, false), (2251736, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (1813527, false), (0, false), (635233, false), (1262215, false), (677551, false), (173798, false), (62158, false), (1619779, false), (654801, false), (152681, false), (1834632, false), (1238800, false), (1630903, false), (1078280, false), (760737, false), (43528, false), (1242896, false), (1287787, false), (1712877, false), (165077, false), (1628522, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 2, 1, 1, 2, 3, 1, 0, 2, 2, 3, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1920702, false), (539931, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3381817, false), (290630, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D49
