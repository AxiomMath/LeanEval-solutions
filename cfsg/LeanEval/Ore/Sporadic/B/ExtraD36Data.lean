module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 36 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D36

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((241135, false), (8, false)), ((127508, false), (8, false)), ((160560, false), (9, false)), ((117102, false), (13, false)), ((160812, false), (13, false)), ((21571, false), (3, false)), ((162401, false), (3, false)), ((82136, false), (15, false)), ((153843, false), (1, false)), ((180337, false), (2, false)), ((12298, false), (12, false)), ((147132, false), (9, false)), ((126043, false), (12, false)), ((258332, false), (9, false)), ((186014, false), (6, false)), ((68485, false), (9, false)), ((91640, false), (0, false)), ((153483, false), (12, false)), ((132759, false), (2, false)), ((96920, false), (13, false)), ((176724, false), (7, false)), ((99846, false), (5, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(81649, false), (187009, false), (542411, false), (1104038, false)]
@[expose] def uL : List (ℕ × Bool) := [(16, false), (3, false), (8, false), (25, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (293743, false), (0, false), (0, false), (291632, false), (2144076, false), (17701, false), (2126733, false), (2415776, false), (2367887, false), (324617, false), (52309, false), (2368428, false), (327618, false), (2110212, false), (287074, false), (2145479, false), (35869, false), (18123, false), (532, false), (2104610, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [13, 15, 2, 4, 1, 3, 13, 9, 4, 6, 9, 4, 4, 15, 9, 4, 5, 14, 13, 13, 15, 5]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3259849, false), (3627110, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((235734, false), (3611275, false))
@[expose] def bL (i : Fin 4) : Bool := (6 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D36
