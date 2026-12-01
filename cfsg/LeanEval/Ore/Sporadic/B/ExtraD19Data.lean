module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 19 (E1) (order 6, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D19

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((13756, false), (530, false)), ((8552, false), (44, false)), ((271504, false), (544, false)), ((268751, false), (44, false)), ((276967, false), (86, false)), ((2123, false), (616, false)), ((275785, false), (29, false)), ((276895, false), (568, false)), ((275906, false), (591, false)), ((275962, false), (619, false)), ((275557, false), (12, false)), ((271444, false), (543, false)), ((15763, false), (602, false)), ((273446, false), (602, false)), ((13325, false), (596, false)), ((271847, false), (58, false)), ((265521, false), (26, false)), ((9541, false), (58, false)), ((277517, false), (545, false)), ((267343, false), (619, false)), ((13663, false), (602, false)), ((276764, false), (596, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(195412, false), (592026, false), (1107603, false), (2098895, false)]
@[expose] def uL : List (ℕ × Bool) := [(48, false), (1, false), (53, false), (21, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (124707, false), (0, false), (19532, false), (0, false), (0, false), (308491, false), (81516, false), (123341, false), (302999, false), (49046, false), (95484, false), (314160, false), (304850, false), (99663, false), (285570, false), (82714, false), (332795, false), (42028, false), (283478, false), (33504, false), (116144, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 2, 7, 2, 13, 12, 1, 15, 5, 7, 12, 7, 8, 13, 10, 12, 6, 9, 14, 15, 1, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((746507, false), (2555397, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3243670, false), (872191, false))
@[expose] def bL (i : Fin 4) : Bool := (5 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D19
