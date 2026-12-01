module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 51 (E1) (order 14, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D51

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((464593, false), (2, false)), ((462819, false), (3, false)), ((371580, false), (3, false)), ((150039, false), (0, false)), ((931005, false), (0, false)), ((568718, false), (2, false)), ((103886, false), (3, false)), ((164547, false), (0, false)), ((775615, false), (0, false)), ((556420, false), (3, false)), ((107540, false), (2, false)), ((614251, false), (0, false)), ((422633, false), (3, false)), ((33327, false), (3, false)), ((321648, false), (2, false)), ((1014392, false), (3, false)), ((323898, false), (2, false)), ((825071, false), (2, false)), ((227481, false), (0, false)), ((721515, false), (2, false)), ((565927, false), (3, false)), ((199459, false), (3, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(106275, false), (980900, false), (1097818, false), (2270104, false)]
@[expose] def uL : List (ℕ × Bool) := [(12, false), (9, false), (20, false), (21, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (148480, false), (0, false), (0, false), (0, false), (28067, false), (31812, false), (38695, false), (47884, false), (25150, false), (164145, false), (266231, false), (49401, false), (177549, false), (273356, false), (149737, false), (327564, false), (26012, false), (442118, false), (28095, false), (292691, false), (48261, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [12, 12, 15, 14, 11, 11, 13, 4, 7, 14, 4, 12, 5, 10, 14, 6, 11, 12, 4, 15, 6, 14]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3786851, false), (192330, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3005808, false), (3294141, false))
@[expose] def bL (i : Fin 4) : Bool := (7 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D51
