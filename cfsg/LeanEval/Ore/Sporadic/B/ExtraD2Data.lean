module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 2 (E1) (order 23, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D2

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((2506228, false), (0, false)), ((2270068, false), (4, false)), ((444538, false), (0, false)), ((2157716, false), (0, false)), ((148749, false), (4, false)), ((355886, false), (4, false)), ((2164426, false), (0, false)), ((222516, false), (5, false)), ((2558644, false), (0, false)), ((133873, false), (4, false)), ((2488753, false), (5, false)), ((2600390, false), (0, false)), ((195085, false), (5, false)), ((2309294, false), (0, false)), ((2334033, false), (5, false)), ((131747, false), (0, false)), ((2550403, false), (1, false)), ((132405, false), (1, false)), ((403723, false), (5, false)), ((2234057, false), (5, false)), ((2166907, false), (4, false)), ((2427791, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := []
@[expose] def uL : List (ℕ × Bool) := []
@[expose] def fN (i : Fin 0) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 0) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(3431719, false), (3710683, false), (2657151, false), (2590060, false), (1857482, false), (1502162, false), (3320353, false), (1565858, false), (2916918, false), (96053, false), (1806861, false), (3484331, false), (2120393, false), (3954787, false), (1137919, false), (790939, false), (1293041, false), (1487516, false), (1897175, false), (2950918, false), (2762549, false), (488943, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 0) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3194533, false), (3381965, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((4122128, false), (867693, false))
@[expose] def bL (i : Fin 0) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D2
