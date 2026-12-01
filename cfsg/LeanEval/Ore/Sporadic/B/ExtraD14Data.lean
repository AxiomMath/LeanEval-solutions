module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 14 (E1) (order 6, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D14

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), true), ((1 : Fin 2), false), ((1 : Fin 2), false), ((1 : Fin 2), false), ((0 : Fin 2), false)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((2602661, false), (0, false)), ((706471, false), (0, false)), ((257539, false), (0, false)), ((2390346, false), (0, false)), ((1122156, false), (0, false)), ((785806, false), (0, false)), ((1336753, false), (0, false)), ((2067611, false), (0, false)), ((2477029, false), (0, false)), ((61554, false), (0, false)), ((3868372, false), (0, false)), ((3284499, false), (0, false)), ((1061115, false), (0, false)), ((2299738, false), (0, false)), ((700889, false), (0, false)), ((1699873, false), (0, false)), ((2300901, false), (0, false)), ((2643257, false), (0, false)), ((2135105, false), (0, false)), ((3598525, false), (0, false)), ((1760093, false), (0, false)), ((2829905, false), (0, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(929, false), (14531, false), (120294, false), (185812, false), (279011, false), (577862, false), (1103978, false), (2102768, false)]
@[expose] def uL : List (ℕ × Bool) := [(306, false), (427, false), (179, false), (278, false), (190, false), (259, false), (439, false), (191, false)]
@[expose] def fN (i : Fin 8) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 8) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (2278, false), (0, false), (0, false), (52677, false), (19865, false), (34012, false), (21993, false), (18640, false), (37913, false), (35968, false), (3139, false), (35012, false), (55709, false), (38915, false), (21620, false), (37941, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [144, 138, 126, 250, 198, 119, 184, 175, 58, 152, 175, 158, 46, 144, 125, 86, 126, 248, 89, 228, 57, 52]
@[expose] def aRed (j : Fin 22) (i : Fin 8) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((1120093, false), (3561235, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((2204481, false), (1384737, false))
@[expose] def bL (i : Fin 8) : Bool := (74 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D14
