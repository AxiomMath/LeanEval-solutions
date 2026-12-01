module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 47 (E1) (order 10, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D47

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1571024, false), (0, false)), ((203405, false), (0, false)), ((178611, false), (16, false)), ((317411, false), (16, false)), ((1363493, false), (16, false)), ((1238616, false), (0, false)), ((1256536, false), (2, false)), ((79253, false), (18, false)), ((1182240, false), (16, false)), ((75241, false), (0, false)), ((1240470, false), (0, false)), ((1453279, false), (16, false)), ((1260082, false), (16, false)), ((1344796, false), (2, false)), ((433368, false), (2, false)), ((1440530, false), (2, false)), ((517690, false), (16, false)), ((446052, false), (0, false)), ((362720, false), (18, false)), ((1275914, false), (2, false)), ((308147, false), (0, false)), ((1299340, false), (16, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(110186, false), (279011, false), (1090610, false), (2669829, false)]
@[expose] def uL : List (ℕ × Bool) := [(67, false), (64, false), (5, false), (7, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (20521, false), (136892, false), (215, false), (0, false), (681741, false), (61085, false), (6655, false), (681427, false), (162523, false), (695179, false), (53714, false), (167649, false), (569138, false), (559260, false), (552847, false), (706809, false), (153616, false), (698325, false), (179899, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [15, 12, 11, 3, 12, 7, 2, 4, 14, 14, 12, 11, 5, 14, 15, 15, 10, 11, 11, 9, 10, 3]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((442309, false), (2123161, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3043648, false), (3722964, false))
@[expose] def bL (i : Fin 4) : Bool := (15 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D47
