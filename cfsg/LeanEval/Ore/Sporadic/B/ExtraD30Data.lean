module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 30 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D30

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1998464, false), (0, false)), ((968244, false), (3, false)), ((945546, false), (3, false)), ((1603525, false), (0, false)), ((947006, false), (1, false)), ((433167, false), (0, false)), ((49801, false), (2, false)), ((685640, false), (0, false)), ((786538, false), (3, false)), ((1107608, false), (0, false)), ((1446652, false), (3, false)), ((1457979, false), (1, false)), ((681684, false), (0, false)), ((1891264, false), (0, false)), ((947677, false), (1, false)), ((810894, false), (0, false)), ((1726397, false), (3, false)), ((787349, false), (2, false)), ((3377, false), (0, false)), ((397710, false), (2, false)), ((134233, false), (0, false)), ((1582328, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(344188, false), (729871, false), (1190517, false), (2171912, false)]
@[expose] def uL : List (ℕ × Bool) := [(68, false), (5, false), (21, false), (69, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (82138, false), (0, false), (168367, false), (0, false), (77629, false), (0, false), (6551, false), (75851, false), (103312, false), (222940, false), (4848, false), (43474, false), (186732, false), (257911, false), (33436, false), (140038, false), (110617, false), (187775, false), (11981, false), (247596, false), (76922, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [9, 9, 11, 9, 6, 0, 10, 12, 4, 8, 15, 13, 5, 5, 3, 3, 1, 15, 4, 13, 1, 1]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1919768, false), (3783182, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3187978, false), (200905, false))
@[expose] def bL (i : Fin 4) : Bool := (8 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D30
