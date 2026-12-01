module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 1 (E1) (order 23, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D1

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((729299, false), (264, false)), ((592363, false), (128, false)), ((535180, false), (40, false)), ((615809, false), (128, false)), ((550479, false), (288, false)), ((659623, false), (256, false)), ((161133, false), (256, false)), ((79428, false), (264, false)), ((209805, false), (384, false)), ((526401, false), (0, false)), ((32508, false), (136, false)), ((677861, false), (416, false)), ((205934, false), (40, false)), ((19061, false), (32, false)), ((590428, false), (0, false)), ((163040, false), (288, false)), ((11619, false), (168, false)), ((745776, false), (32, false)), ((97609, false), (392, false)), ((549962, false), (136, false)), ((23239, false), (128, false)), ((532436, false), (296, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := []
@[expose] def uL : List (ℕ × Bool) := []
@[expose] def fN (i : Fin 0) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 0) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(4090148, false), (1717448, false), (3570535, false), (1955906, false), (3676023, false), (3849896, false), (2949980, false), (1213992, false), (14259, false), (3485315, false), (895118, false), (2576808, false), (3049094, false), (3164583, false), (3411398, false), (1863505, false), (710146, false), (3153163, false), (1865934, false), (170459, false), (1490799, false), (3844074, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 0) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2210999, false), (3185964, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((4071235, false), (3945895, false))
@[expose] def bL (i : Fin 0) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D1
