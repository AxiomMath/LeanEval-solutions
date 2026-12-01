module

public import LeanEval.Ore.Sporadic.B5B.CoverData

/-!
# B5B: kernel checks for the cover tables

* every row `Lat i` of the Sylow `L` commutes with `V = ρ(v'')`;
* the conjugating word of row `i` commutes with `V` and conjugates `Lat i` onto the representative of its class;
* each representative matrix has `R^8 = 1` and `R^25 = R`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open T2

/-- the matrix of `v'' = (abb)³` -/
@[expose] def Vm : List (List ℕ) := wm Wvpp

/-- Boolean check: `A` commutes with `Vm`. -/
@[expose] def commV (A : List (List ℕ)) : Bool := mmul A Vm == mmul Vm A

/-- Matrix of the `k`-th representative word. -/
@[expose] def repM (k : ℕ) : List (List ℕ) := wm (repW.getD k [])

/-- Boolean check of the `i`-th row of the lattice table. -/
@[expose] def rowChk (i : ℕ) : Bool :=
  let cw := rowCw.getD i []
  commV (Lat i) && commV (wm cw) && decide (rowCls.getD i 0 < 13) &&
    (mmul (wm (invWord cw)) (mmul (Lat i) (wm cw)) == repM (rowCls.getD i 0))

/-- Boolean check of the `k`-th representative. -/
@[expose] def repChk (k : ℕ) : Bool :=
  mpow (repM k) 8 == idM && mpow (repM k) 25 == repM k

/-- There are `13` representative words. -/
theorem repW_length : repW.length = 13 := by decide +kernel
/-- The class table has `256` entries. -/
theorem rowCls_length : rowCls.length = 256 := by decide +kernel
/-- The conjugator table has `256` entries. -/
theorem rowCw_length : rowCw.length = 256 := by decide +kernel
/-- All `256` row checks succeed (kernel). -/
theorem rowChk_all : (List.range 256).all rowChk = true := by decide +kernel
/-- All `13` representative checks succeed (kernel). -/
theorem repChk_all : (List.range 13).all repChk = true := by decide +kernel

end CFSG.LeanEval.Ore.M.C5B.B5B
