module

public import LeanEval.Ore.Sporadic.LyR3.Five.F5Chk
public import LeanEval.Ore.Sporadic.LyR3.Five.F5Bit
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5A, part (b): remaining kernel checks (`chkD`, `chkP`, `chkW`)

The digit-table, power-table and word-nonemptiness checks of the Sylow-5 certificate for `Ly` (ATLAS of Finite Groups), each by kernel evaluation.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.F5

theorem chkD_true : ((List.range 15625).foldl (bitStep fpTab) (true, 0)).1 = true := by
  decide +kernel

theorem chkP_true : chkP = true := by quickRfl

theorem chkW_true : (List.range 38).all (fun i => (tWs.getD i []).all fun l => decide (l ≠ 0)) = true := by
  decide +kernel

end CFSG.LeanEval.Ore.LyR3.F5
