module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 57 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D57

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1593721, false), (1, false)), ((1094646, false), (0, false)), ((1264544, false), (2, false)), ((1259915, false), (0, false)), ((1219843, false), (1, false)), ((672032, false), (0, false)), ((1153727, false), (3, false)), ((548944, false), (2, false)), ((1255874, false), (3, false)), ((13205, false), (1, false)), ((1257547, false), (1, false)), ((1152626, false), (0, false)), ((108640, false), (1, false)), ((2219, false), (3, false)), ((1079178, false), (3, false)), ((1749029, false), (0, false)), ((534421, false), (3, false)), ((706467, false), (1, false)), ((600145, false), (2, false)), ((740051, false), (3, false)), ((1770036, false), (0, false)), ((47042, false), (2, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1040558, false), (3544334, false)]
@[expose] def uL : List (ℕ × Bool) := [(5, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (1476264, false), (0, false), (390370, false), (1568080, false), (1080050, false), (124487, false), (1152710, false), (1215984, false), (427156, false), (326362, false), (426680, false), (1489035, false), (144998, false), (4, false), (301796, false), (1228466, false), (1515850, false), (255118, false), (168423, false), (310460, false), (360530, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 0, 3, 3, 3, 3, 0, 2, 1, 0, 3, 3, 3, 1, 3, 1, 0, 3, 2, 3, 3, 3]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2230930, false), (2153167, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((715232, false), (1065606, false))
@[expose] def bL (i : Fin 2) : Bool := (3 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D57
