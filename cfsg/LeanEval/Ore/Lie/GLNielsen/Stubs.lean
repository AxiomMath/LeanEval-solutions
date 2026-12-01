module

public import LeanEval.Ore.Lie.GLCore.Defs
public import LeanEval.Ore.Lie.GLNielsen.BnNonprimary
public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import LeanEval.Ore.Lie.GLNielsen.MrOne

/-!
# Nielsen pieces N1, N4 (landed elsewhere; this file is now an empty placeholder); N5 is `MrOne.lean`

Formerly placeholders so that `nielsen_two` (N6) could be proved before the pieces landed; no
the file contains no `sorry`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

end CFSG.LeanEval.Ore.GLNielsen
