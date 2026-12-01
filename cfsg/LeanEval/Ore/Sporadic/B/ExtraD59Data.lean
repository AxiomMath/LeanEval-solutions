module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 59 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D59

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1061373, false), (6, false)), ((1681194, false), (2, false)), ((1229033, false), (6, false)), ((652403, false), (6, false)), ((1820031, false), (4, false)), ((221293, false), (6, false)), ((1251790, false), (6, false)), ((86902, false), (4, false)), ((755668, false), (0, false)), ((618667, false), (4, false)), ((1307478, false), (0, false)), ((164021, false), (0, false)), ((760006, false), (4, false)), ((563116, false), (6, false)), ((544594, false), (4, false)), ((1139786, false), (4, false)), ((154970, false), (4, false)), ((637732, false), (0, false)), ((670793, false), (4, false)), ((1111030, false), (6, false)), ((761045, false), (2, false)), ((2545, false), (6, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1701626, false), (2735239, false)]
@[expose] def uL : List (ℕ × Bool) := [(1, false), (5, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (176702, false), (0, false), (600551, false), (629237, false), (924699, false), (646447, false), (461555, false), (489665, false), (139326, false), (115982, false), (702236, false), (811613, false), (280381, false), (889971, false), (760005, false), (625769, false), (790750, false), (140778, false), (1036421, false), (348724, false), (1014567, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [1, 1, 3, 2, 3, 1, 2, 2, 2, 1, 1, 0, 2, 3, 0, 2, 3, 1, 0, 0, 1, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3475074, false), (1704161, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((342319, false), (601722, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D59
