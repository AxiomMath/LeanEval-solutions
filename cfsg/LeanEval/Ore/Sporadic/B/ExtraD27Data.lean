module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 27 (E1) (order 6, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D27

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((425616, false), (0, false)), ((752994, false), (9, false)), ((682953, false), (9, false)), ((560761, false), (0, false)), ((305658, false), (0, false)), ((693336, false), (9, false)), ((83994, false), (0, false)), ((403740, false), (8, false)), ((1026664, false), (8, false)), ((189413, false), (0, false)), ((762659, false), (0, false)), ((639823, false), (0, false)), ((22194, false), (1, false)), ((561921, false), (1, false)), ((111433, false), (0, false)), ((55805, false), (0, false)), ((153299, false), (1, false)), ((963795, false), (8, false)), ((437806, false), (1, false)), ((173531, false), (1, false)), ((381832, false), (9, false)), ((967748, false), (9, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(12437, false), (33539, false), (69485, false), (153993, false), (530032, false), (3432428, false)]
@[expose] def uL : List (ℕ × Bool) := [(22, false), (20, false), (1026, false), (1041, false), (15, false), (1, false)]
@[expose] def fN (i : Fin 6) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 6) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (1316193, false), (3490, false), (1067253, false), (1054340, false), (282121, false), (0, false), (1331207, false), (282329, false), (279559, false), (1067449, false), (269222, false), (1328370, false), (1070255, false), (1318205, false), (1334438, false), (281609, false), (6886, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [32, 3, 45, 30, 47, 16, 50, 46, 16, 15, 7, 15, 56, 6, 48, 13, 38, 7, 58, 62, 15, 22]
@[expose] def aRed (j : Fin 22) (i : Fin 6) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((537512, false), (2913778, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((4075338, false), (1104919, false))
@[expose] def bL (i : Fin 6) : Bool := (37 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D27
