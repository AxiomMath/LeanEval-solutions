module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 53 (E1) (order 14, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D53

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((2023443, false), (1, false)), ((398023, false), (1, false)), ((398356, false), (0, false)), ((790809, false), (2, false)), ((135781, false), (0, false)), ((21423, false), (2, false)), ((1722504, false), (0, false)), ((833063, false), (2, false)), ((1180942, false), (2, false)), ((1712023, false), (1, false)), ((138775, false), (0, false)), ((51185, false), (2, false)), ((1584391, false), (1, false)), ((1232278, false), (2, false)), ((1205568, false), (0, false)), ((1715348, false), (3, false)), ((585976, false), (3, false)), ((62244, false), (1, false)), ((937137, false), (2, false)), ((1082450, false), (1, false)), ((557514, false), (1, false)), ((1061440, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(135919, false), (1606190, false)]
@[expose] def uL : List (ℕ × Bool) := [(2, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (45001, false), (280469, false), (907761, false), (2147580, false), (849556, false), (69908, false), (2398114, false), (597539, false), (381766, false), (615894, false), (67833, false), (2165675, false), (2635144, false), (47577, false), (2227135, false), (795935, false), (128150, false), (54347, false), (846177, false), (534909, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 1, 2, 3, 0, 1, 2, 2, 3, 2, 3, 1, 1, 1, 1, 0, 2, 0, 1, 1, 2, 1]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2632906, false), (2628264, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((262419, false), (534158, false))
@[expose] def bL (i : Fin 2) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D53
