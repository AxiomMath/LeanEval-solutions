module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 13 (E1) (order 3, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D13

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((329715, false), (2, false)), ((619725, false), (1, false)), ((14013, false), (1, false)), ((2573072, false), (0, false)), ((329818, false), (0, false)), ((2950443, false), (2, false)), ((2314422, false), (3, false)), ((881326, false), (1, false)), ((278835, false), (3, false)), ((2709386, false), (1, false)), ((2650585, false), (3, false)), ((2245785, false), (0, false)), ((2447267, false), (1, false)), ((2507640, false), (1, false)), ((2496143, false), (0, false)), ((2831481, false), (0, false)), ((410627, false), (0, false)), ((272846, false), (0, false)), ((2439376, false), (1, false)), ((2697674, false), (0, false)), ((553853, false), (0, false)), ((2823650, false), (1, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(7027, false), (9855, false), (19706, false), (36473, false), (68694, false), (134203, false), (262859, false), (527921, false), (1050838, false), (2099421, false)]
@[expose] def uL : List (ℕ × Bool) := [(2083, false), (2210, false), (188, false), (369, false), (2380, false), (2549, false), (384, false), (2186, false), (432, false), (342, false)]
@[expose] def fN (i : Fin 10) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 10) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (3401, false), (3349, false), (0, false), (2636, false), (3536, false), (1157, false), (2954, false), (2752, false), (3974, false), (1926, false), (1113, false), (2062, false), (745, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [546, 973, 534, 371, 177, 497, 267, 545, 609, 386, 1021, 31, 272, 142, 918, 651, 73, 688, 685, 126, 198, 986]
@[expose] def aRed (j : Fin 22) (i : Fin 10) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3577051, false), (3561235, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((648477, false), (833005, false))
@[expose] def bL (i : Fin 10) : Bool := (690 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D13
