module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 48 (E1) (order 20, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D48

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((144790, false), (7, false)), ((469463, false), (5, false)), ((468050, false), (11, false)), ((7349, false), (13, false)), ((341427, false), (5, false)), ((197133, false), (11, false)), ((372445, false), (13, false)), ((48047, false), (7, false)), ((441123, false), (4, false)), ((434658, false), (7, false)), ((8199, false), (6, false)), ((48047, false), (2, false)), ((500587, false), (11, false)), ((295403, false), (15, false)), ((472398, false), (11, false)), ((393379, false), (0, false)), ((37177, false), (15, false)), ((65576, false), (3, false)), ((199873, false), (13, false)), ((144877, false), (13, false)), ((205135, false), (2, false)), ((138316, false), (4, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(827872, false), (1312936, false)]
@[expose] def uL : List (ℕ × Bool) := [(8, false), (16, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(82033, false), (394905, false), (2276207, false), (0, false), (0, false), (362636, false), (2404449, false), (315337, false), (55669, false), (430071, false), (464097, false), (56040, false), (2226094, false), (370267, false), (2162781, false), (207944, false), (2520088, false), (207581, false), (2174109, false), (2099465, false), (228948, false), (70333, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [0, 0, 0, 1, 2, 3, 0, 0, 0, 2, 1, 3, 2, 1, 1, 1, 2, 3, 0, 3, 1, 0]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3760029, false), (1109589, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((1338536, false), (677168, false))
@[expose] def bL (i : Fin 2) : Bool := (2 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D48
