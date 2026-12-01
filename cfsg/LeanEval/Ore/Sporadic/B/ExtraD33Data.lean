module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 33 (E1) (order 9, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D33

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((850863, false), (1, false)), ((299402, false), (1, false)), ((285610, false), (1, false)), ((822730, false), (129, false)), ((797407, false), (129, false)), ((671723, false), (1, false)), ((918477, false), (129, false)), ((678414, false), (128, false)), ((869701, false), (1, false)), ((58053, false), (0, false)), ((1045844, false), (128, false)), ((255234, false), (0, false)), ((784845, false), (1, false)), ((122853, false), (129, false)), ((592024, false), (128, false)), ((848845, false), (0, false)), ((308697, false), (1, false)), ((450857, false), (128, false)), ((905137, false), (1, false)), ((30197, false), (128, false)), ((787062, false), (129, false)), ((430324, false), (128, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1540259, false), (2301145, false)]
@[expose] def uL : List (ℕ × Bool) := [(1, false), (3, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (309789, false), (568388, false), (30163, false), (242420, false), (610351, false), (1007959, false), (8107, false), (385413, false), (553708, false), (221840, false), (603225, false), (389181, false), (34062, false), (132021, false), (76723, false), (958440, false), (498513, false), (909701, false), (252742, false), (232383, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [1, 3, 3, 0, 1, 3, 1, 1, 3, 0, 0, 3, 3, 1, 3, 3, 1, 2, 2, 0, 0, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((671738, false), (3830582, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3156285, false), (4084000, false))
@[expose] def bL (i : Fin 2) : Bool := (3 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D33
