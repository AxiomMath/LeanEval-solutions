module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 24 (E1) (order 30, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D24

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1033817, false), (0, false)), ((98041, false), (1, false)), ((900237, false), (1, false)), ((977579, false), (3, false)), ((697599, false), (3, false)), ((671396, false), (0, false)), ((166477, false), (0, false)), ((878655, false), (1, false)), ((636243, false), (3, false)), ((877635, false), (2, false)), ((752088, false), (2, false)), ((1035925, false), (1, false)), ((542836, false), (3, false)), ((486480, false), (3, false)), ((474221, false), (3, false)), ((782212, false), (2, false)), ((975300, false), (2, false)), ((373010, false), (2, false)), ((613640, false), (2, false)), ((628946, false), (3, false)), ((987113, false), (3, false)), ((631542, false), (1, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := []
@[expose] def uL : List (ℕ × Bool) := []
@[expose] def fN (i : Fin 0) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 0) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(1062305, false), (2276674, false), (3973027, false), (704184, false), (2591964, false), (2484398, false), (4029509, false), (1756524, false), (2155137, false), (1114819, false), (4130133, false), (634188, false), (3979377, false), (2105167, false), (694077, false), (46750, false), (2178835, false), (1600547, false), (2735596, false), (4030966, false), (3666172, false), (3338520, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 0) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3242771, false), (2046431, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2783515, false), (2565726, false))
@[expose] def bL (i : Fin 0) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D24
