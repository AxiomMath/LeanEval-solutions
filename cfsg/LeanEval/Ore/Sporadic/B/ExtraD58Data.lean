module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 58 (E1) (order 12, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D58

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), true), ((0 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((495105, false), (1, false)), ((71200, false), (0, false)), ((144003, false), (2, false)), ((283372, false), (0, false)), ((1041739, false), (0, false)), ((767880, false), (2, false)), ((949799, false), (0, false)), ((859060, false), (2, false)), ((306661, false), (0, false)), ((541197, false), (3, false)), ((931406, false), (1, false)), ((925157, false), (0, false)), ((837004, false), (0, false)), ((849256, false), (0, false)), ((236126, false), (0, false)), ((483292, false), (2, false)), ((189986, false), (1, false)), ((372411, false), (3, false)), ((183233, false), (3, false)), ((895388, false), (2, false)), ((971644, false), (1, false)), ((49093, false), (2, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(890278, false), (2366042, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (64, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(251640, false), (160205, false), (0, false), (316573, false), (328778, false), (1060158, false), (0, false), (401214, false), (1191882, false), (56582, false), (1369063, false), (307055, false), (404824, false), (417381, false), (1160996, false), (1256369, false), (1061006, false), (1382044, false), (475473, false), (325600, false), (91609, false), (160554, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 1, 1, 1, 0, 2, 3, 0, 1, 1, 1, 3, 0, 2, 1, 1, 2, 3, 3, 0, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((2114147, false), (3758770, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3304800, false), (740796, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D58
