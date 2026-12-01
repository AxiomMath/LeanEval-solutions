module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 20 (E1) (order 10, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D20

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((35649, false), (10, false)), ((204565, false), (15, false)), ((136503, false), (14, false)), ((27687, false), (15, false)), ((242593, false), (15, false)), ((52442, false), (11, false)), ((14995, false), (5, false)), ((162493, false), (7, false)), ((232958, false), (4, false)), ((22682, false), (15, false)), ((246885, false), (4, false)), ((220482, false), (8, false)), ((31878, false), (1, false)), ((222578, false), (11, false)), ((79041, false), (11, false)), ((125693, false), (7, false)), ((62650, false), (11, false)), ((145701, false), (2, false)), ((254223, false), (5, false)), ((29368, false), (6, false)), ((195360, false), (7, false)), ((73339, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(754789, false), (2273782, false)]
@[expose] def uL : List (ℕ × Bool) := [(4, false), (2, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(1297772, false), (0, false), (0, false), (374978, false), (1059731, false), (496636, false), (49713, false), (1096060, false), (1347868, false), (399868, false), (1199119, false), (149886, false), (1108683, false), (215742, false), (1277583, false), (148916, false), (11905, false), (1306807, false), (1422847, false), (1454490, false), (109838, false), (339874, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 2, 1, 1, 1, 1, 0, 1, 3, 3, 1, 1, 0, 3, 1, 1, 3, 0, 1, 1, 1, 2]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((632979, false), (130178, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((542576, false), (605824, false))
@[expose] def bL (i : Fin 2) : Bool := (2 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D20
