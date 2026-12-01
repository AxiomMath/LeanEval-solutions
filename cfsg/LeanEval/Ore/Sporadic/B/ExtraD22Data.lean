module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 22 (E1) (order 15, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D22

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((780452, false), (9, false)), ((815108, false), (0, false)), ((729833, false), (1, false)), ((235977, false), (0, false)), ((572139, false), (1, false)), ((167289, false), (8, false)), ((89978, false), (1, false)), ((1007978, false), (1, false)), ((788767, false), (8, false)), ((107761, false), (0, false)), ((307339, false), (1, false)), ((199026, false), (0, false)), ((578236, false), (1, false)), ((870032, false), (0, false)), ((865031, false), (0, false)), ((962630, false), (9, false)), ((274806, false), (8, false)), ((513594, false), (9, false)), ((219544, false), (8, false)), ((266237, false), (8, false)), ((239068, false), (1, false)), ((418877, false), (9, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := []
@[expose] def uL : List (ℕ × Bool) := []
@[expose] def fN (i : Fin 0) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 0) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(1961345, false), (1010624, false), (1860958, false), (931029, false), (508302, false), (4037369, false), (1970461, false), (2511311, false), (2575186, false), (853833, false), (2593401, false), (798558, false), (1036509, false), (1443786, false), (622935, false), (243895, false), (2262998, false), (2893605, false), (3278686, false), (2439324, false), (1105303, false), (3395031, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 0) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2887521, false), (3956938, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2405274, false), (187297, false))
@[expose] def bL (i : Fin 0) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D22
