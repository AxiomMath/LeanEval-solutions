module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 52 (E1) (order 28, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D52

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1076311, false), (2, false)), ((254093, false), (4, false)), ((100312, false), (6, false)), ((1088958, false), (0, false)), ((358071, false), (0, false)), ((295513, false), (2, false)), ((1500010, false), (6, false)), ((1393967, false), (4, false)), ((413351, false), (4, false)), ((482310, false), (6, false)), ((322777, false), (2, false)), ((468551, false), (6, false)), ((1235387, false), (4, false)), ((1201070, false), (4, false)), ((1150452, false), (4, false)), ((43880, false), (6, false)), ((278985, false), (0, false)), ((323252, false), (2, false)), ((1475839, false), (6, false)), ((295091, false), (4, false)), ((1057273, false), (4, false)), ((34784, false), (4, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1347705, false), (2357692, false)]
@[expose] def uL : List (ℕ × Bool) := [(1, false), (3, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (934671, false), (370598, false), (673591, false), (801422, false), (831748, false), (1048232, false), (47878, false), (760096, false), (244721, false), (343308, false), (646904, false), (815173, false), (711013, false), (808946, false), (801531, false), (487718, false), (468420, false), (98920, false), (34687, false), (426556, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [1, 3, 3, 1, 1, 3, 1, 2, 1, 2, 0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 2, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1877811, false), (1499480, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2191290, false), (2180702, false))
@[expose] def bL (i : Fin 2) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D52
