module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 15 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D15

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((71043, false), (2140, false)), ((66252, false), (2089, false)), ((4985, false), (15, false)), ((1789, false), (2055, false)), ((340, false), (2065, false)), ((17800, false), (43, false)), ((4728, false), (88, false)), ((71269, false), (2101, false)), ((67511, false), (2082, false)), ((4474, false), (2165, false)), ((66622, false), (2052, false)), ((5854, false), (2141, false)), ((83513, false), (75, false)), ((2037, false), (113, false)), ((69850, false), (42, false)), ((122, false), (31, false)), ((491, false), (66, false)), ((16430, false), (2080, false)), ((87318, false), (24, false)), ((22453, false), (43, false)), ((82292, false), (111, false)), ((65780, false), (2137, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(361141, false), (632609, false), (1249208, false), (2308078, false)]
@[expose] def uL : List (ℕ × Bool) := [(15, false), (12, false), (14, false), (9, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (193705, false), (93813, false), (219923, false), (162310, false), (244823, false), (178414, false), (72335, false), (154678, false), (112260, false), (206417, false), (218403, false), (130101, false), (133283, false), (200490, false), (153126, false), (227312, false), (168303, false), (190611, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [5, 6, 15, 13, 8, 6, 2, 13, 14, 9, 10, 3, 9, 12, 5, 3, 1, 14, 2, 0, 15, 10]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1008653, false), (2555443, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3292828, false), (872072, false))
@[expose] def bL (i : Fin 4) : Bool := (3 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D15
