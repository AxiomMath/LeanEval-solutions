module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 19 (order 8, class size 661022208000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C19

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((577123, false), (6, false)), ((378548, false), (2, false)), ((1612118, false), (0, false)), ((1653517, false), (0, false)), ((1639049, false), (2, false)), ((308258, false), (6, false)), ((1098335, false), (4, false)), ((1072188, false), (0, false)), ((802978, false), (0, false)), ((1645212, false), (0, false)), ((1386164, false), (6, false)), ((1944140, false), (0, false)), ((620505, false), (0, false)), ((1663173, false), (6, false)), ((553548, false), (0, false)), ((1088320, false), (6, false)), ((1387759, false), (6, false)), ((1323828, false), (6, false)), ((840126, false), (6, false)), ((638256, false), (0, false)), ((1417362, false), (6, false)), ((571627, false), (4, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(47467, false), (543062, false), (1202425, false), (2238599, false)]
@[expose] def uL : List (ℕ × Bool) := [(3, false), (16, false), (23, false), (21, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (204325, false), (0, false), (350457, false), (67977, false), (483566, false), (468495, false), (286862, false), (88508, false), (340779, false), (29650, false), (275145, false), (358086, false), (198208, false), (163620, false), (89816, false), (198392, false), (352990, false), (267347, false), (289231, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [13, 12, 7, 11, 2, 6, 9, 8, 8, 0, 6, 2, 13, 12, 1, 14, 2, 0, 13, 11, 13, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((425840, false), (36682, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((990734, false), (3033360, false))
@[expose] def bL (i : Fin 4) : Bool := (10 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C19
