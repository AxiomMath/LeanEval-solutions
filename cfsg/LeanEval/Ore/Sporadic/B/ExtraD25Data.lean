module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 25 (E1) (order 6, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D25

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((332989, false), (0, false)), ((38075, false), (4, false)), ((73343, false), (4, false)), ((165139, false), (6, false)), ((710955, false), (6, false)), ((921515, false), (6, false)), ((883256, false), (4, false)), ((50999, false), (0, false)), ((458056, false), (0, false)), ((438789, false), (2, false)), ((311511, false), (0, false)), ((273353, false), (2, false)), ((145350, false), (4, false)), ((280875, false), (6, false)), ((317462, false), (4, false)), ((295987, false), (6, false)), ((11431, false), (2, false)), ((281770, false), (0, false)), ((323479, false), (6, false)), ((430093, false), (4, false)), ((274412, false), (4, false)), ((326442, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(86675, false), (146244, false), (279618, false), (541259, false), (1079584, false), (2102190, false)]
@[expose] def uL : List (ℕ × Bool) := [(9, false), (130, false), (7, false), (17, false), (128, false), (144, false)]
@[expose] def fN (i : Fin 6) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 6) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (37749, false), (39842, false), (0, false), (44210, false), (6676, false), (32938, false), (20759, false), (54723, false), (62079, false), (57163, false), (17980, false), (14787, false), (59084, false), (53670, false), (38461, false), (17537, false), (50778, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [56, 18, 46, 57, 48, 35, 48, 16, 18, 5, 23, 60, 24, 15, 57, 6, 62, 34, 12, 15, 10, 41]
@[expose] def aRed (j : Fin 22) (i : Fin 6) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1847337, false), (2789061, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((662159, false), (1110497, false))
@[expose] def bL (i : Fin 6) : Bool := (52 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D25
