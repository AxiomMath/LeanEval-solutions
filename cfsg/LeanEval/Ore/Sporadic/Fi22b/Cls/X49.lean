module

public import LeanEval.Ore.Sporadic.Fi22b.ClassGlueX
public import LeanEval.Ore.Sporadic.Fi22b.ClassDataX
public import LeanEval.Ore.Sporadic.Fi22b.Member
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO49D
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO49_R0
public import LeanEval.Ore.Sporadic.Fi22b.Cls.XO49_R1

public section

namespace CFSG.LeanEval.Ore.Fi22S

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open CFSG.Monster.B.Fischer

theorem classOKX_49 : classOK4X memK (xW.getD 49 []) 18 cgX49 gpX49 fxX49
    oAX49 oRX49 oGX49 oFX49 (xB.getD 49 0) = true := by
  decide +kernel

theorem covX_49 : ∀ i < 6, covOK (oRX49.getD i []).length 0 (oslX49 i) = true := by
  decide +kernel

theorem hsX_49 : ∀ i < 6, ∀ s ∈ oslX49 i, repsPart (cfg (gpX49.map fun c => (c, c)) (FXof2 (fxX49.map fun t => ((t.1, t.1), t.2, t.2))) cgX49 cgX49) oAX49 oRX49 i s.1 s.2 = true := by
  intro i hi s hs
  interval_cases i
  · simp only [oslX49, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_49_0
  · simp only [oslX49, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    · exact rsliceX_49_1
  · simp only [oslX49, List.not_mem_nil] at hs
  · simp only [oslX49, List.not_mem_nil] at hs
  · simp only [oslX49, List.not_mem_nil] at hs
  · simp only [oslX49, List.not_mem_nil] at hs

theorem centX_49 :
    Nat.card {h : fi22P // h.1 * repXP (xW.getD 49 []) = repXP (xW.getD 49 []) * h.1} ≤ xB.getD 49 0 :=
  cent_le_of_classOK4X (fun x h => memK_sound x h) classOKX_49 oslX49 covX_49 hsX_49

theorem repXC_49 : repXC (xW.getD 49 []) = cgX49 := repXC_of_classOK4X classOKX_49

end CFSG.LeanEval.Ore.Fi22S
