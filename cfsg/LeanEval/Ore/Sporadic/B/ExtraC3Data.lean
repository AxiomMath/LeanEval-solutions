module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 3 (order 2, class size 56925): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((679190, false), (0, false)), ((629461, false), (3, false)), ((283496, false), (3, false)), ((326731, false), (2, false)), ((680352, false), (2, false)), ((181016, false), (2, false)), ((570933, false), (3, false)), ((1006197, false), (0, false)), ((128157, false), (0, false)), ((443452, false), (3, false)), ((130849, false), (1, false)), ((508706, false), (0, false)), ((163533, false), (0, false)), ((179644, false), (0, false)), ((223609, false), (3, false)), ((1033856, false), (2, false)), ((835220, false), (1, false)), ((953906, false), (2, false)), ((979514, false), (0, false)), ((109970, false), (0, false)), ((231917, false), (3, false)), ((383104, false), (2, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1, false), (22, false), (256, false), (750, false), (1160, false), (2114, false), (4138, false), (8264, false), (16490, false), (32902, false), (65696, false), (131306, false), (262144, false), (524360, false), (1048812, false), (2097322, false)]
@[expose] def uL : List (ℕ × Bool) := [(82858, false), (34308, false), (18786, false), (104459, false), (2691, false), (69909, false), (54977, false), (23414, false), (85632, false), (84724, false), (23230, false), (71912, false), (4079, false), (623, false), (102523, false), (122534, false)]
@[expose] def fN (i : Fin 16) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 16) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (10, false), (0, false), (0, false), (0, false), (108, false), (136, false), (6, false), (2, false), (170, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [47342, 22936, 12120, 33742, 47061, 36876, 56094, 31579, 9995, 9970, 53407, 48335, 48891, 26265, 35146, 55607, 47539, 64430, 45025, 18477, 39573, 9034]
@[expose] def aRed (j : Fin 22) (i : Fin 16) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((337982, false), (1243899, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((897512, false), (3475967, false))
@[expose] def bL (i : Fin 16) : Bool := (34853 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
