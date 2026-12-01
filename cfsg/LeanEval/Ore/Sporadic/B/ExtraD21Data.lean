module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 21 (E1) (order 15, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D21

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((657689, false), (64, false)), ((146790, false), (13, false)), ((415574, false), (64, false)), ((665126, false), (77, false)), ((670811, false), (8, false)), ((4216, false), (72, false)), ((414274, false), (64, false)), ((280409, false), (13, false)), ((393540, false), (69, false)), ((525077, false), (5, false)), ((31670, false), (13, false)), ((266855, false), (68, false)), ((267865, false), (4, false)), ((796143, false), (4, false)), ((5236, false), (68, false)), ((279114, false), (8, false)), ((799684, false), (73, false)), ((272673, false), (4, false)), ((929058, false), (4, false)), ((554457, false), (73, false)), ((943133, false), (76, false)), ((812128, false), (8, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := []
@[expose] def uL : List (ℕ × Bool) := []
@[expose] def fN (i : Fin 0) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 0) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(2089240, false), (2452838, false), (2520405, false), (1131732, false), (2488253, false), (733665, false), (3525040, false), (2127774, false), (1221964, false), (898652, false), (1615077, false), (1363755, false), (2116616, false), (503348, false), (2824483, false), (604649, false), (1354642, false), (1022043, false), (999783, false), (3273686, false), (1544177, false), (1573760, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 0) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2772406, false), (831329, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3712523, false), (739706, false))
@[expose] def bL (i : Fin 0) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D21
