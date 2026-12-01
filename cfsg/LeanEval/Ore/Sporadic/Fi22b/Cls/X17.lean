module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO17D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO17_R0

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_17 : classOK4X memK (xW.getD 17 []) 30 cgX17 gpX17 fxX17
    oAX17 oRX17 oGX17 oFX17 (xB.getD 17 0) = true := by
  decide +kernel

theorem covX_17 : ∀ i < 6, covOK (oRX17.getD i []).length 0 (oslX17 i) = true := by
  decide +kernel

theorem hsX_17 : ∀ i < 6, ∀ s ∈ oslX17 i, repsPart (cfg (gpX17.map fun c => (c, c)) (FXof2 (fxX17.map fun t => ((t.1, t.1), t.2, t.2))) cgX17 cgX17) oAX17 oRX17 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX17, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_17_0
  · simp only [oslX17, List.not_mem_nil] at hs
  · simp only [oslX17, List.not_mem_nil] at hs
  · simp only [oslX17, List.not_mem_nil] at hs
  · simp only [oslX17, List.not_mem_nil] at hs
  · simp only [oslX17, List.not_mem_nil] at hs

theorem centX_17 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 17 []) = repXP (xW.getD 17 []) * h.1} ≤ xB.getD 17 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_17 oslX17 covX_17 hsX_17

theorem repXC_17 : repXC (xW.getD 17 []) = cgX17 := repXC_of_classOK4X classOKX_17

end CFSG.LeanEval.Ore.Fi22S
