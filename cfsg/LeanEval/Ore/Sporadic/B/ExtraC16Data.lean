module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 2-class 16 (order 4, class size 6885648000): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C16

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1670540, false), (2, false)), ((152210, false), (1, false)), ((1709122, false), (2, false)), ((613346, false), (2, false)), ((756786, false), (0, false)), ((242110, false), (0, false)), ((1575993, false), (2, false)), ((1787153, false), (1, false)), ((102543, false), (3, false)), ((570530, false), (0, false)), ((170093, false), (0, false)), ((139550, false), (1, false)), ((529034, false), (1, false)), ((725248, false), (1, false)), ((1593103, false), (3, false)), ((1306272, false), (1, false)), ((1145461, false), (1, false)), ((619836, false), (1, false)), ((108463, false), (3, false)), ((606677, false), (1, false)), ((1614067, false), (0, false)), ((252725, false), (3, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1999, false), (6351, false), (41904, false), (74456, false), (395899, false), (674116, false), (1057558, false), (2228334, false)]
@[expose] def uL : List (ℕ × Bool) := [(596, false), (20, false), (595, false), (733, false), (141, false), (159, false), (520, false), (707, false)]
@[expose] def fN (i : Fin 8) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 8) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (10759, false), (0, false), (0, false), (156458, false), (0, false), (133768, false), (141453, false), (150335, false), (158174, false), (149772, false), (558, false), (26848, false), (10974, false), (18984, false), (585, false), (25449, false), (139605, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [55, 43, 25, 161, 27, 191, 226, 159, 28, 225, 184, 9, 208, 140, 253, 43, 203, 3, 113, 140, 196, 172]
@[expose] def aRed (j : Fin 22) (i : Fin 8) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1051883, false), (4056172, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3604598, false), (2263696, false))
@[expose] def bL (i : Fin 8) : Bool := (152 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C16
