module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 18 (order 16, class size 1322044416000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C18

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1090236, false), (0, false)), ((1257069, false), (5, false)), ((655123, false), (1, false)), ((1710803, false), (5, false)), ((1821608, false), (0, false)), ((1628822, false), (4, false)), ((1167299, false), (4, false)), ((1218047, false), (5, false)), ((560509, false), (0, false)), ((666031, false), (1, false)), ((94611, false), (4, false)), ((1183060, false), (5, false)), ((1220011, false), (4, false)), ((1798159, false), (5, false)), ((186068, false), (5, false)), ((1806677, false), (4, false)), ((1655994, false), (1, false)), ((190650, false), (4, false)), ((1800216, false), (1, false)), ((1241973, false), (4, false)), ((1814965, false), (1, false)), ((565699, false), (5, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(868522, false), (1265277, false)]
@[expose] def uL : List (ℕ × Bool) := [(3, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (2148050, false), (144498, false), (2597243, false), (184272, false), (47888, false), (2563430, false), (2166819, false), (2462632, false), (281160, false), (24889, false), (1367, false), (2594013, false), (2504756, false), (2533929, false), (26474, false), (2102871, false), (2506672, false), (2467967, false), (2154658, false), (2510443, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 3, 2, 1, 3, 3, 3, 3, 3, 1, 1, 1, 3, 0, 0, 1, 1, 1, 2, 1, 3, 1]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2090887, false), (102436, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2417185, false), (3747621, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C18
