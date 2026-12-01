module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 35 (E1) (order 18, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D35

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((1083276, false), (13, false)), ((1379408, false), (13, false)), ((1383346, false), (3, false)), ((111445, false), (11, false)), ((1423933, false), (14, false)), ((273748, false), (8, false)), ((77630, false), (13, false)), ((98880, false), (3, false)), ((1359613, false), (2, false)), ((35546, false), (12, false)), ((275376, false), (9, false)), ((1348758, false), (10, false)), ((1125193, false), (12, false)), ((1157884, false), (3, false)), ((373309, false), (3, false)), ((306719, false), (10, false)), ((1161242, false), (13, false)), ((1423144, false), (15, false)), ((1083378, false), (15, false)), ((1091636, false), (5, false)), ((1126421, false), (5, false)), ((1059976, false), (15, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(858713, false), (1284801, false)]
@[expose] def uL : List (ℕ × Bool) := [(66, false), (64, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(2501529, false), (0, false), (438932, false), (209016, false), (179375, false), (61436, false), (0, false), (377379, false), (2240094, false), (2216703, false), (468934, false), (2458752, false), (2224626, false), (164977, false), (2202524, false), (360006, false), (2345753, false), (2439518, false), (50066, false), (219269, false), (2473891, false), (136692, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 3, 3, 3, 3, 0, 2, 3, 0, 2, 3, 1, 3, 3, 1, 3, 0, 2, 2, 2, 1, 3]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1948613, false), (3089112, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3004390, false), (1268077, false))
@[expose] def bL (i : Fin 2) : Bool := (1 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D35
