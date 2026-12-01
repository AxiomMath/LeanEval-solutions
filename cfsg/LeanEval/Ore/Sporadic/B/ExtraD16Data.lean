module

public import LeanEval.Ore.Sporadic.Local.XClassTab
public import LeanEval.Ore.Sporadic.Local.BA.Tab

/-! B piece A, Co2 class 16 (E1) (order 24, class size -): data. -/

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.D16

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

@[expose] def x : SW 2 := [((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true), ((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), true), ((1 : Fin 2), true)]
@[expose] def y : SW 2 := [((1 : Fin 2), false), ((0 : Fin 2), true)]
@[expose] def preL : List ((ℕ × Bool) × (ℕ × Bool)) := [((873153, false), (0, false)), ((249141, false), (0, false)), ((842409, false), (4, false)), ((57633, false), (5, false)), ((444722, false), (4, false)), ((360666, false), (4, false)), ((517563, false), (4, false)), ((316407, false), (5, false)), ((666724, false), (0, false)), ((389196, false), (0, false)), ((285611, false), (0, false)), ((380842, false), (5, false)), ((843828, false), (0, false)), ((555884, false), (4, false)), ((190767, false), (5, false)), ((1023270, false), (1, false)), ((302725, false), (1, false)), ((900026, false), (4, false)), ((68684, false), (4, false)), ((12821, false), (0, false)), ((654476, false), (4, false)), ((1019783, false), (1, false))]
@[expose] def pre (j : Fin 22) : (ℕ × Bool) × (ℕ × Bool) := preL.getD j ((0, false), (0, false))
@[expose] def fL : List (ℕ × Bool) := [(1701554, false), (2325724, false)]
@[expose] def uL : List (ℕ × Bool) := [(5, false), (4, false)]
@[expose] def fN (i : Fin 2) : ℕ × Bool := fL.getD i (0, false)
@[expose] def uN (i : Fin 2) : ℕ × Bool := uL.getD i (0, false)
@[expose] def eL : List (ℕ × Bool) := [(0, false), (516808, false), (0, false), (134535, false), (703074, false), (1025739, false), (554811, false), (235414, false), (799846, false), (448402, false), (889157, false), (286144, false), (92801, false), (92628, false), (580594, false), (639280, false), (471839, false), (322905, false), (796495, false), (356446, false), (755880, false), (999407, false)]
@[expose] def eRed (j : Fin 22) : ℕ × Bool := eL.getD j (0, false)
@[expose] def aL : List ℕ := [3, 0, 2, 0, 3, 2, 0, 3, 0, 1, 3, 3, 3, 0, 0, 3, 3, 1, 1, 2, 1, 3]
@[expose] def aRed (j : Fin 22) (i : Fin 2) : Bool := (aL.getD j 0).testBit i
@[expose] def w₁ : (ℕ × Bool) × (ℕ × Bool) := ((3284777, false), (192329, false))
@[expose] def w₂ : (ℕ × Bool) × (ℕ × Bool) := ((3064358, false), (2153162, false))
@[expose] def bL (i : Fin 2) : Bool := (0 : ℕ).testBit i

set_option maxRecDepth 100000

theorem hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)) := by decide +kernel
theorem hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0 := by decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.D16
