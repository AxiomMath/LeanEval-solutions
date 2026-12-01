module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 23 (E1) (order 30, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D23

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), false)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((173546, false), (10, false)), ((202017, false), (4, false)), ((142097, false), (10, false)), ((108372, false), (7, false)), ((204542, false), (2, false)), ((138606, false), (11, false)), ((110025, false), (7, false)), ((34130, false), (2, false)), ((132597, false), (5, false)), ((179743, false), (15, false)), ((100370, false), (14, false)), ((225010, false), (12, false)), ((102789, false), (14, false)), ((207334, false), (6, false)), ((163215, false), (3, false)), ((234624, false), (14, false)), ((62082, false), (13, false)), ((10598, false), (11, false)), ((235241, false), (5, false)), ((173200, false), (12, false)), ((128901, false), (12, false)), ((84928, false), (9, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := []
@[expose] def uL : List (ℕ × Bool) := []
@[expose] def fN (i : Fin 0) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 0) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(1233928, false), (520413, false), (2082927, false), (1622268, false), (3262511, false), (3427695, false), (2929720, false), (1694195, false), (656813, false), (1303977, false), (2498473, false), (1323622, false), (35528, false), (1162158, false), (1706580, false), (1223321, false), (933609, false), (3540392, false), (115847, false), (3485176, false), (2867621, false), (1844866, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 0) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((484703, false), (917541, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2843899, false), (3723039, false))
@[expose] def bL (i : Fin 0) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D23
