module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO38D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO38_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_38 : classOK4X memK (xW.getD 38 []) 18 cgX38 gpX38 fxX38
    oAX38 oRX38 oGX38 oFX38 (xB.getD 38 0) = true := by
  decide +kernel

theorem covX_38 : ∀ i < 6, covOK (oRX38.getD i []).length 0 (oslX38 i) = true := by
  decide +kernel

theorem hsX_38 : ∀ i < 6, ∀ s ∈ oslX38 i, repsPart (cfg (gpX38.map fun c => (c, c)) (FXof2 (fxX38.map fun t => ((t.1, t.1), t.2, t.2))) cgX38 cgX38) oAX38 oRX38 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX38, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_38_0
  · simp only [oslX38, List.not_mem_nil] at hs
  · simp only [oslX38, List.not_mem_nil] at hs
  · simp only [oslX38, List.not_mem_nil] at hs
  · simp only [oslX38, List.not_mem_nil] at hs
  · simp only [oslX38, List.not_mem_nil] at hs

theorem centX_38 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 38 []) = repXP (xW.getD 38 []) * h.1} ≤ xB.getD 38 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_38 oslX38 covX_38 hsX_38

theorem repXC_38 : repXC (xW.getD 38 []) = cgX38 := repXC_of_classOK4X classOKX_38

end CFSG.LeanEval.Ore.Fi22S
