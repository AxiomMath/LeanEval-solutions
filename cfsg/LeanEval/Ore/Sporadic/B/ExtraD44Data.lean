module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 44 (E1) (order 15, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D44

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((0 : Fin 2), true), ((0 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((334540, false), (134, false)), ((130761, false), (2, false)), ((383739, false), (1, false)), ((34969, false), (5, false)), ((304182, false), (130, false)), ((350559, false), (129, false)), ((318118, false), (130, false)), ((110180, false), (132, false)), ((333927, false), (5, false)), ((338866, false), (130, false)), ((124145, false), (3, false)), ((300487, false), (132, false)), ((285509, false), (129, false)), ((285868, false), (130, false)), ((130079, false), (133, false)), ((69504, false), (5, false)), ((273754, false), (1, false)), ((21421, false), (3, false)), ((316599, false), (6, false)), ((273161, false), (129, false)), ((30721, false), (5, false)), ((64710, false), (131, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(309332, false), (555680, false)]
@[expose] def uL : List (ℕ × Bool) := [(8, false), (1, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (1137091, false), (2116910, false), (0, false), (217028, false), (124695, false), (74801, false), (112789, false), (1085211, false), (3347484, false), (1175050, false), (2187317, false), (3282053, false), (3157250, false), (213189, false), (1137016, false), (1180594, false), (85245, false), (132317, false), (1272386, false), (1263715, false), (190514, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [2, 0, 2, 1, 0, 2, 3, 3, 2, 2, 2, 0, 0, 3, 1, 1, 1, 1, 1, 0, 2, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3967971, false), (1277457, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1386960, false), (186230, false))
@[expose] def bL (i : Fin 2) : Bool := (3 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D44
