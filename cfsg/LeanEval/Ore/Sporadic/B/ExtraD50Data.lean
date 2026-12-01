module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 50 (E1) (order 7, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D50

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((543463, false), (2, false)), ((74335, false), (3, false)), ((634492, false), (7, false)), ((548002, false), (5, false)), ((528089, false), (2, false)), ((559330, false), (22, false)), ((573934, false), (2, false)), ((115620, false), (4, false)), ((66468, false), (19, false)), ((82926, false), (5, false)), ((26699, false), (16, false)), ((104312, false), (5, false)), ((17233, false), (7, false)), ((100273, false), (3, false)), ((548373, false), (3, false)), ((65030, false), (4, false)), ((546154, false), (3, false)), ((532930, false), (6, false)), ((3996, false), (23, false)), ((9896, false), (16, false)), ((34916, false), (21, false)), ((599633, false), (21, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(35282, false), (1006907, false), (1456399, false), (2363288, false)]
@[expose] def uL : List (ℕ × Bool) := [(1, false), (16, false), (21, false), (7, false)]
@[expose] def fN (i : Fin 4) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 4) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (396107, false), (0, false), (79382, false), (19181, false), (149807, false), (405929, false), (224518, false), (221077, false), (80824, false), (264171, false), (150839, false), (132073, false), (148794, false), (210796, false), (93067, false), (162261, false), (409921, false), (471108, false), (262937, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [1, 14, 7, 7, 2, 1, 5, 6, 4, 11, 6, 10, 3, 7, 13, 7, 12, 0, 2, 10, 6, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 4) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2009271, false), (2839748, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((4165566, false), (463538, false))
@[expose] def bL (i : Fin 4) : Bool := (14 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D50
