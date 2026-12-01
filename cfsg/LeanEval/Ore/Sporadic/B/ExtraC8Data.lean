module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 8 (order 8, class size 82627776000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C8

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1959043, false), (0, false)), ((546296, false), (0, false)), ((106931, false), (0, false)), ((627130, false), (1, false)), ((106661, false), (0, false)), ((1100196, false), (0, false)), ((807052, false), (3, false)), ((102626, false), (2, false)), ((1682072, false), (0, false)), ((815245, false), (0, false)), ((124558, false), (2, false)), ((1371835, false), (2, false)), ((1166341, false), (1, false)), ((1436035, false), (3, false)), ((1153805, false), (3, false)), ((1382508, false), (1, false)), ((327897, false), (2, false)), ((378643, false), (3, false)), ((349436, false), (3, false)), ((343568, false), (3, false)), ((1399833, false), (3, false)), ((19714, false), (3, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(153303, false), (548580, false), (1163659, false), (2396886, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (3, false), (21, false), (23, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (294029, false), (0, false), (932, false), (32639, false), (376459, false), (36729, false), (62032, false), (375311, false), (77287, false), (283396, false), (384426, false), (304149, false), (102532, false), (337260, false), (1, false), (60888, false), (18712, false), (294656, false), (380329, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [14, 12, 1, 12, 11, 10, 2, 8, 11, 2, 0, 8, 3, 3, 13, 6, 14, 14, 0, 5, 8, 11]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3321889, false), (3529546, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2621907, false), (1521207, false))
@[expose] def bL (i : Fin 4) : Bool := (5 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C8
