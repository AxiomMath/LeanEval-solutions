module

public import LeanEval.Ore.Sporadic.BD.P3A.PermCheck
public import CFSG.Certificates.Kernel.Orders.Fi22.RelsBind

/-!
# P3A: kernel checks, part 2 — `b`, the Fi22 relators and the four conjugation identities
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- the inverse word -/
@[expose] def invL (w : List (Nat × Bool)) : List (Nat × Bool) := w.reverse.map fun l => (l.1, !l.2)

theorem chk_cb : evalG cc ci dd di Bw = cb := by decide +kernel
theorem chk_bi : evalG cc ci dd di (invL Bw) = bi := by decide +kernel
theorem chk_rels : CFSG.KD.OrdFi22.rels.all (fun r => evalG cc ci cb bi r == idC) = true := by
  decide +kernel
theorem chk_Ca : mc (mc cc cc) ci = evalG cc ci cb bi [(0, true)] := by decide +kernel
theorem chk_Cb : mc (mc cc cb) ci = evalG cc ci cb bi [(0, true), (1, true), (0, true)] := by
  decide +kernel
theorem chk_Da : mc (mc dd cc) di = evalG cc ci cb bi u3w := by decide +kernel
theorem chk_Db : mc (mc dd cb) di = evalG cc ci cb bi u4w := by decide +kernel
theorem chk_c1 : (cc == idC) = false := by decide +kernel

end CFSG.LeanEval.Ore.P3A
