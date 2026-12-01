module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 42 (E1) (order 5, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D42

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((789613, false), (1, false)), ((273649, false), (41, false)), ((529200, false), (0, false)), ((554863, false), (10, false)), ((280725, false), (43, false)), ((422098, false), (32, false)), ((11514, false), (42, false)), ((816017, false), (41, false)), ((415287, false), (11, false)), ((267954, false), (2, false)), ((665587, false), (33, false)), ((395210, false), (33, false)), ((792143, false), (2, false)), ((412273, false), (41, false)), ((2859, false), (40, false)), ((12349, false), (42, false)), ((152669, false), (1, false)), ((279343, false), (1, false)), ((533434, false), (10, false)), ((8870, false), (33, false)), ((945548, false), (42, false)), ((395672, false), (3, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(82602, false), (151938, false), (297412, false), (526740, false), (1100657, false), (2101117, false)]
@[expose] def uL : List (ℕ × Bool) := [(23, false), (154, false), (152, false), (139, false), (136, false), (14, false)]
@[expose] def fN (i : Fin 6) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 6) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (23827, false), (28429, false), (0, false), (13443, false), (55784, false), (25953, false), (41076, false), (30486, false), (53560, false), (9320, false), (60466, false), (27038, false), (62197, false), (12149, false), (20260, false), (10741, false), (28760, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [30, 6, 13, 43, 20, 18, 52, 59, 62, 16, 42, 42, 13, 13, 24, 5, 8, 50, 24, 34, 61, 38]
@[expose] def aRed (j : Fin 22) (i : Fin 6) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((97505, false), (3389933, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2062034, false), (3986445, false))
@[expose] def bL (i : Fin 6) : Bool := (57 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D42
