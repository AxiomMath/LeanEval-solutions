module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 26 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D26

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1307176, false), (4, false)), ((1256773, false), (6, false)), ((1293542, false), (6, false)), ((374279, false), (4, false)), ((1350893, false), (2, false)), ((359292, false), (2, false)), ((430601, false), (2, false)), ((216706, false), (2, false)), ((116712, false), (6, false)), ((1439552, false), (6, false)), ((1094354, false), (0, false)), ((1234079, false), (0, false)), ((1428009, false), (2, false)), ((1481197, false), (6, false)), ((1124941, false), (0, false)), ((1109294, false), (2, false)), ((150446, false), (4, false)), ((210683, false), (6, false)), ((1398126, false), (6, false)), ((433205, false), (4, false)), ((70681, false), (6, false)), ((1252340, false), (2, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(181601, false), (298114, false), (1692457, false), (2738576, false)]
@[expose] def uL : List (ℕ × Bool) := [(14, false), (4, false), (3, false), (11, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (633068, false), (25924, false), (3535, false), (20447, false), (41481, false), (602905, false), (524352, false), (612837, false), (643370, false), (31730, false), (629634, false), (547655, false), (618598, false), (649742, false), (617707, false), (545544, false), (579258, false), (618340, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [11, 15, 2, 12, 4, 7, 10, 5, 2, 12, 12, 12, 10, 15, 3, 13, 15, 12, 10, 1, 14, 8]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1842733, false), (3185738, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1768636, false), (833005, false))
@[expose] def bL (i : Fin 4) : Bool := (5 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D26
