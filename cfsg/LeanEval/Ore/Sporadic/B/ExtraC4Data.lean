module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 4 (order 2, class size 28690200): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C4

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((284238, false), (33, false)), ((311585, false), (32, false)), ((812834, false), (18, false)), ((299868, false), (0, false)), ((312118, false), (16, false)), ((308119, false), (19, false)), ((796687, false), (34, false)), ((25899, false), (18, false)), ((48099, false), (32, false)), ((289600, false), (34, false)), ((14528, false), (16, false)), ((792304, false), (49, false)), ((9465, false), (18, false)), ((545002, false), (32, false)), ((290169, false), (19, false)), ((63773, false), (18, false)), ((314485, false), (49, false)), ((24169, false), (3, false)), ((578536, false), (32, false)), ((299206, false), (50, false)), ((21441, false), (1, false)), ((792567, false), (16, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1983, false), (3014, false), (4287, false), (9131, false), (16779, false), (33377, false), (66324, false), (131371, false), (262347, false), (524694, false), (1049207, false), (2097181, false)]
@[expose] def uL : List (ℕ × Bool) := [(2112, false), (702, false), (8286, false), (8429, false), (9188, false), (8355, false), (744, false), (10616, false), (10252, false), (132, false), (2678, false), (2367, false)]
@[expose] def fN (i : Fin 12) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 12) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (981, false), (0, false), (342, false), (0, false), (126, false), (733, false), (55, false), (244, false), (828, false), (88, false), (1009, false), (310, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2286, 2611, 3423, 2908, 2870, 1720, 3096, 3935, 3401, 3811, 1445, 3097, 3479, 2842, 2265, 3245, 3675, 318, 528, 1690, 247, 1685]
@[expose] def aRed (j : Fin 22) (i : Fin 12) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2718171, false), (2632693, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1089952, false), (865837, false))
@[expose] def bL (i : Fin 12) : Bool := (2746 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C4
