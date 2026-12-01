module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 37 (E1) (order 24, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D37

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((867043, false), (5, false)), ((760765, false), (4, false)), ((565483, false), (5, false)), ((964218, false), (5, false)), ((801351, false), (1, false)), ((220389, false), (1, false)), ((342290, false), (4, false)), ((981291, false), (5, false)), ((948705, false), (1, false)), ((797220, false), (5, false)), ((868878, false), (4, false)), ((321677, false), (5, false)), ((20580, false), (1, false)), ((502152, false), (1, false)), ((771498, false), (0, false)), ((673791, false), (4, false)), ((783760, false), (1, false)), ((234312, false), (4, false)), ((589936, false), (0, false)), ((877049, false), (1, false)), ((1009131, false), (1, false)), ((836789, false), (1, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(913070, false), (1144257, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (149806, false), (0, false), (109927, false), (89908, false), (463064, false), (2336325, false), (464747, false), (2475308, false), (398017, false), (2427233, false), (2357899, false), (2362237, false), (2214998, false), (488667, false), (2129811, false), (347467, false), (2448732, false), (2331659, false), (2241859, false), (2247949, false), (50960, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 0, 1, 1, 1, 0, 3, 0, 0, 3, 3, 0, 0, 2, 0, 1, 3, 1, 3, 3, 3, 3]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2523877, false), (3925477, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3982743, false), (3799951, false))
@[expose] def bL (i : Fin 2) : Bool := (3 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D37
